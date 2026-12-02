"""Canonical-key shards, durable disjoint-range assembly, and flat pair storage.

Stable shard order gives exactly the original global child IDs. No cell group
is split. Shared output files are never truncated after assembly starts. Each
shard's assembled ranges are fsynced before its commit marker, and only then
may its local payload be deleted. Parent maps and reverse incidence retain
the original formats used by classification and the deadend cascade.
"""
from pathlib import Path
from collections import Counter
import hashlib
import heapq
import json
import os
import shutil
import struct
import time

import numpy as np
from anton_cache_core import atomic_json
from storage import allocate, completed, done, finish_file, header_offset, log, run_helper, syncdir

FORMAT = 'anton-parallel-finalize-v1'
DEFAULT_ROWS = 1 << 26
DEFAULT_WORKERS = 32
PAYLOADS = ('cells.bin', 'coverage.bin', 'offsets.bin', 'incidence.bin', 'pairs.bin')


def read(path):
    return json.loads(Path(path).read_text())


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def file_digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        while block := f.read(8 << 20):
            h.update(block)
    return h.hexdigest()


def checkpoint_json(path, value):
    atomic_json(path, value)
    syncdir(Path(path).parent)


def execute_task(helper, meta):
    """Worker-side commit protocol; no MPI or mathematical decisions here."""
    helper = Path(helper).with_name('finalize_ops')
    path = Path(meta['path'])
    token = meta.get('checkpoint')
    existing = completed(path)
    directory_op = meta['op'] in ('finalize_plan', 'finalize_shard')
    if existing is None and directory_op and path.is_dir():
        existing = read(path / 'result.json')
        if existing.get('checkpoint') != token:
            raise RuntimeError('Renamed finalization checkpoint identity differs')
        checkpoint_json(done(path), existing)
    if existing is not None:
        if token is not None and existing.get('checkpoint') != token:
            raise RuntimeError('Finalization task identity differs')
        return existing
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = Path(str(path) + '.partial')
    if temp.is_symlink():
        raise RuntimeError('Linked finalization scratch is unsupported')
    if temp.is_dir():
        shutil.rmtree(temp)
    elif temp.exists():
        temp.unlink()
    command = [str(temp) if x == '@OUTPUT@' else x for x in meta['command']]
    info = run_helper(helper, command)
    if any(info.get(k) != v for k, v in meta.get('expected', {}).items()):
        raise RuntimeError('Finalization helper result disagrees with planned task')
    if token is not None:
        info['checkpoint'] = token
    if directory_op:
        checkpoint_json(temp / 'result.json', info)
        syncdir(temp)
        os.replace(temp, path)
        syncdir(path.parent)
        checkpoint_json(done(path), info)
    elif meta['op'] == 'finalize_assemble':
        # The helper fsynced all disjoint destination ranges before returning.
        atomic_json(temp, info)
        info = finish_file(temp, path, info)
    elif meta['op'] == 'map_slice':
        info = finish_file(temp, path, info)
    else:
        raise ValueError('Unknown finalization task')
    return info


def accept(meta, result, arrays):
    item = completed(meta['path'])
    if arrays or item is None or item.get('checkpoint') != meta.get('checkpoint'):
        raise RuntimeError('Finalization task was not durably committed')
    if any(item.get(k) != v for k, v in meta.get('expected', {}).items()):
        raise RuntimeError('Committed finalization result disagrees with plan')


def settings(args):
    rows = int(getattr(args, 'finalize_rows', DEFAULT_ROWS))
    workers = int(getattr(args, 'finalize_workers', DEFAULT_WORKERS))
    if rows < 1 or workers < 1:
        raise ValueError('Finalization rows/workers must be positive')
    return rows, workers


def validate_plan(root, identity):
    from disk_reclaim import checked_file
    plan = root / 'plan'
    meta = completed(plan)
    if meta is None or meta.get('checkpoint') != digest([identity, 'plan']):
        raise RuntimeError('Finalization plan is missing or differs')
    n, count, k = len(identity['source_files']), meta['shards'], identity['config']['size']
    if meta['rows'] != sum(identity['source_rows']) or meta['inputs'] != n or meta['target_rows'] != identity['target_rows']:
        raise RuntimeError('Finalization plan totals differ')
    for name, size in [('ranges.bin', count * n * 16), ('rows.bin', count * 8),
                       ('first.bin', count * k), ('last.bin', count * k), ('input-rows.bin', n * 8)]:
        checked_file(plan / name, size)
    if list(map(int, np.fromfile(plan / 'input-rows.bin', dtype='<u8'))) != identity['source_rows']:
        raise RuntimeError('Planned input lengths differ')
    rows = np.fromfile(plan / 'rows.bin', dtype='<u8')
    if sum(map(int, rows)) != meta['rows'] or (count and (rows == 0).any()):
        raise RuntimeError('Invalid shard row counts')
    if count:
        ranges = np.memmap(plan / 'ranges.bin', dtype='<u8', mode='r', shape=(count, n, 2))
        previous = np.zeros(n, dtype=np.uint64)
        for i in range(count):
            interval = ranges[i]
            if not np.array_equal(interval[:, 0], previous) or np.any(interval[:, 1] < interval[:, 0]):
                raise RuntimeError('Shard ranges overlap or leave gaps')
            if sum(map(int, interval[:, 1] - interval[:, 0])) != int(rows[i]):
                raise RuntimeError('Shard range total differs')
            previous = interval[:, 1].copy()
        if list(map(int, previous)) != identity['source_rows']:
            raise RuntimeError('Shard ranges do not cover every source row')
        del ranges
        first = np.fromfile(plan / 'first.bin', dtype=np.uint8).reshape(count, k)
        last = np.fromfile(plan / 'last.bin', dtype=np.uint8).reshape(count, k)
        for i in range(count):
            if bytes(first[i][::-1]) > bytes(last[i][::-1]) or (i and bytes(last[i - 1][::-1]) >= bytes(first[i][::-1])):
                raise RuntimeError('Canonical-key shard boundaries overlap or are unsorted')
        if int(rows.max()) != meta['max_shard_rows']:
            raise RuntimeError('Largest shard count differs')
    else:
        first = last = np.empty((0, k), dtype=np.uint8)
    if meta['max_shard_rows'] > max(2 * identity['target_rows'], 4096):
        raise RuntimeError('An indivisible canonical-key group exceeds the memory cap; increase --finalize-rows before planning')
    return meta, rows, first, last


def shard_path(root, i):
    return root / 'shards' / f'{i:08d}'


def shard_token(identity, i):
    return digest([identity, 'shard', i])


def validate_shard(root, identity, i, rows, first, last, payload=True):
    from disk_reclaim import checked_file
    path = shard_path(root, i)
    item = completed(path)
    cfg = identity['config']
    parts = (cfg['parents'] + cfg['part_rows'] - 1) // cfg['part_rows']
    expected = {'rows': int(rows), 'shard': i, 'parents': cfg['parents'],
                'part_rows': cfg['part_rows'], 'parts': parts,
                'checkpoint': shard_token(identity, i)}
    if item is None or any(item.get(k) != v for k, v in expected.items()):
        raise RuntimeError(f'Finalization shard {i} is not committed to this plan')
    children = item['children']
    if type(children) is not int or not 0 <= children <= int(rows):
        raise RuntimeError('Invalid shard child count')
    if read(path / 'result.json') != item:
        raise RuntimeError('Shard commit records disagree')
    checked_file(path / 'parts.bin', (parts + 1) * 8)
    offsets = np.fromfile(path / 'parts.bin', dtype='<u8')
    if offsets[0] != 0 or int(offsets[-1]) != int(rows) or np.any(offsets[1:] < offsets[:-1]):
        raise RuntimeError('Shard parent partitions lost records')
    if payload:
        for name, length in [('cells.bin', children * cfg['size']), ('coverage.bin', children * 8),
                             ('offsets.bin', (children + 1) * 8), ('incidence.bin', int(rows) * 8), ('pairs.bin', int(rows) * 16)]:
            checked_file(path / name, length)
        if children:
            with (path / 'cells.bin').open('rb') as f:
                a = f.read(cfg['size']); f.seek((children - 1) * cfg['size']); b = f.read(cfg['size'])
            if a != bytes(first) or b != bytes(last):
                raise RuntimeError('Shard canonical endpoints disagree with range plan')
        with (path / 'offsets.bin').open('rb') as f:
            a = struct.unpack('<Q', f.read(8))[0]
            f.seek(children * 8); b = struct.unpack('<Q', f.read(8))[0]
        if a != 0 or b != int(rows):
            raise RuntimeError('Shard incidence endpoints differ')
    return item, offsets


def build_index(root, identity, plan, rows, first, last):
    from disk_reclaim import checked_file, remove_directory
    final = root / 'index'
    if completed(final) is not None or (final / 'result.json').is_file():
        return validate_index(root, identity, plan)
    temp = root / 'index.partial'
    if temp.exists():
        remove_directory(temp)
    temp.mkdir()
    cfg = identity['config']; p = cfg['parents']; partrows = cfg['part_rows']
    per_parent = cfg['divisors'] - cfg['size'] + 1
    parts = (p + partrows - 1) // partrows
    starts = np.arange(parts, dtype=np.uint64) * np.uint64(partrows)
    cursor = starts * np.uint64(per_parent)
    childbase = rowbase = 0; last_message = time.monotonic()
    with (temp / 'layout.bin').open('wb') as out, (temp / 'children.bin').open('wb') as cc:
        for i, count in enumerate(rows):
            item, offsets = validate_shard(root, identity, i, count, first[i], last[i])
            np.asarray([childbase, rowbase], dtype='<u8').tofile(out)
            cursor.astype('<u8', copy=False).tofile(out)
            np.asarray([item['children']], dtype='<u8').tofile(cc)
            cursor += offsets[1:] - offsets[:-1]
            childbase += item['children']; rowbase += int(count)
            if time.monotonic() - last_message >= 30:
                log(f'FINALIZE index: shards={i+1:,}/{len(rows):,}; children={childbase:,}')
                last_message = time.monotonic()
        for stream in (out, cc):
            stream.flush(); os.fsync(stream.fileno())
    expected = np.minimum(starts + np.uint64(partrows), np.uint64(p)) * np.uint64(per_parent)
    if not np.array_equal(cursor, expected) or rowbase != plan['rows']:
        raise RuntimeError('Global parent-part counts disagree with all labelled extensions')
    item = {'checkpoint': digest([identity, 'index']), 'rows': rowbase, 'children': childbase,
            'shards': plan['shards'], 'parts': parts, 'parents': p, 'part_rows': partrows,
            'layout_sha256': file_digest(temp / 'layout.bin'), 'children_sha256': file_digest(temp / 'children.bin')}
    checkpoint_json(temp / 'result.json', item)
    syncdir(temp); os.replace(temp, final); syncdir(root)
    checkpoint_json(done(final), item)
    return item


def validate_index(root, identity, plan):
    from disk_reclaim import checked_file
    path = root / 'index'
    item = completed(path)
    if item is None and path.is_dir() and (path / 'result.json').is_file():
        item = read(path / 'result.json'); checkpoint_json(done(path), item)
    cfg = identity['config']; parts = (cfg['parents'] + cfg['part_rows'] - 1) // cfg['part_rows']
    expected = {'checkpoint': digest([identity, 'index']), 'shards': plan['shards'], 'rows': plan['rows'],
                'parts': parts, 'parents': cfg['parents'], 'part_rows': cfg['part_rows']}
    if item is None or any(item.get(k) != v for k, v in expected.items()) or read(path / 'result.json') != item:
        raise RuntimeError('Global child/parent offset checkpoint differs')
    checked_file(path / 'layout.bin', plan['shards'] * (parts + 2) * 8)
    checked_file(path / 'children.bin', plan['shards'] * 8)
    if file_digest(path / 'layout.bin') != item['layout_sha256'] or file_digest(path / 'children.bin') != item['children_sha256']:
        raise RuntimeError('Global assembly offsets changed')
    return item


def prepare_shards(work, config, paths, weights_path, args, scheduler):
    from disk_reclaim import list_inputs, require_space, remove_directory
    work = Path(work); root = work / 'parallel-finalize'
    target_rows, workers = settings(args)
    identity = {'format': FORMAT, 'config': config, 'target_rows': target_rows,
                'source_files': [str(Path(p).relative_to(work)) for p in paths],
                'source_rows': [completed(p)['rows'] for p in paths]}
    root.mkdir(exist_ok=True)
    if (root / 'config.json').exists() and read(root / 'config.json') != identity:
        raise RuntimeError('Finalization plan settings/source level changed; retain its saved settings')
    checkpoint_json(root / 'config.json', identity)
    inputs = list_inputs(root / 'inputs.list', paths)
    planpath = root / 'plan'
    if completed(planpath) is None:
        log(f'SIZE {config["size"]} FINALIZE: planning canonical-key shards; target_rows={target_rows:,}')
        meta = {'op': 'finalize_plan', 'path': str(planpath), 'checkpoint': digest([identity, 'plan']),
                'command': ['plan', config['size'], str(inputs), target_rows, '@OUTPUT@'],
                'expected': {'rows': sum(identity['source_rows']), 'inputs': len(paths), 'target_rows': target_rows}}
        scheduler.map(f'SIZE {config["size"]} finalization range planning', [(meta, [])], accept, 1)
    plan, counts, first, last = validate_plan(root, identity)
    existing_bytes = 0; pending = []
    for i, count in enumerate(counts):
        path = shard_path(root, i)
        if completed(path) is None:
            partial = Path(str(path) + '.partial')
            if partial.exists():
                remove_directory(partial)
            pending.append(i)
        else:
            info, _ = validate_shard(root, identity, i, count, first[i], last[i])
            existing_bytes += 24 * int(count) + (config['size'] + 16) * info['children'] + 8
    # Before sorted-input reclamation the old conservative bound remains valid.
    bound = sum(int(counts[i]) * (config['size'] + 40) + 8 for i in pending)
    require_space(work, f'size {config["size"]} remaining finalization shards', bound)
    limit = min(workers, scheduler.workers)
    log(f'SIZE {config["size"]} FINALIZE: shards={len(counts):,}; preserved={len(counts)-len(pending):,}; '
        f'pending={len(pending):,}; workers={limit}; max_shard_rows={plan["max_shard_rows"]:,}')
    def jobs():
        for i in pending:
            meta = {'op': 'finalize_shard', 'path': str(shard_path(root, i)), 'checkpoint': shard_token(identity, i),
                    'expected': {'rows': int(counts[i]), 'shard': i, 'parents': config['parents'], 'part_rows': config['part_rows']},
                    'command': ['shard', config['size'], str(inputs), str(planpath / 'ranges.bin'), i, len(paths),
                                str(weights_path), header_offset(weights_path), config['parents'], config['divisors'],
                                config['part_rows'], max(2 * target_rows, 4096), '@OUTPUT@']}
            yield meta, []
    scheduler.map(f'SIZE {config["size"]} parallel finalization shards', jobs(), accept, limit)
    index = build_index(root, identity, plan, counts, first, last)
    log(f'SIZE {config["size"]} FINALIZE shards committed: children={index["children"]:,}; incidences={index["rows"]:,}')
    return index


def assembly_token(identity, index, i):
    return digest([identity, 'assemble', index['layout_sha256'], index['children_sha256'], i])


def assembled_path(root, i):
    return root / 'assembly' / f'{i:08d}.json'


def reclaim_shard(root, i):
    path = shard_path(root, i)
    for name in PAYLOADS:
        f = path / name
        if f.is_symlink():
            raise RuntimeError('Linked shard payload cannot be reclaimed')
        f.unlink(missing_ok=True)
    syncdir(path)


def assemble_table(work, config, args, scheduler):
    from disk_reclaim import checked_file, require_space, remove_directory, retire_levels, quantities
    work = Path(work); root = work / 'parallel-finalize'
    identity = read(root / 'config.json')
    if identity.get('format') != FORMAT or identity.get('config') != config:
        raise RuntimeError('Finalization checkpoint identity differs')
    if identity['target_rows'] != settings(args)[0]:
        raise RuntimeError('Resume with the saved --finalize-rows setting')
    plan, counts, first, last = validate_plan(root, identity)
    index = validate_index(root, identity, plan)
    children = np.fromfile(root / 'index/children.bin', dtype='<u8')
    sizes = {'cells.bin': index['children'] * config['size'], 'coverage.bin': index['children'] * 8,
             'offsets.bin': (index['children'] + 1) * 8, 'incidence.bin': index['rows'] * 8, 'pairs.bin': index['rows'] * 16}
    building = work / 'table.building'; allocation = root / 'allocation.json'
    allocation_info = {'format': FORMAT, 'identity': digest(identity), 'index': index, 'files': sizes}
    if allocation.exists():
        if read(allocation) != allocation_info:
            raise RuntimeError('Assembly allocation identity differs')
        for name, length in sizes.items():
            checked_file(building / name, length)
    else:
        if list((root / 'assembly').glob('*.done.json')):
            raise RuntimeError('Assembly commits exist without their allocation record')
        if building.exists():
            remove_directory(building)
        building.mkdir()
        for name, length in sizes.items():
            allocate(building / name, length)
        with (building / 'offsets.bin').open('r+b') as f:
            f.seek(index['children'] * 8); f.write(struct.pack('<Q', index['rows'])); f.flush(); os.fsync(f.fileno())
        syncdir(building); syncdir(work)
        checkpoint_json(allocation, allocation_info)
    pending = []; already = 0; childbase = rowbase = 0; expected = {}
    for i, count in enumerate(counts):
        expected[i] = {'rows': int(count), 'children': int(children[i]), 'child_base': childbase, 'row_base': rowbase, 'shard': i}
        item = completed(assembled_path(root, i))
        if item is not None:
            if item.get('checkpoint') != assembly_token(identity, index, i) or any(item.get(k) != v for k, v in expected[i].items()):
                raise RuntimeError('Assembled range commit differs from deterministic global offsets')
            validate_shard(root, identity, i, count, first[i], last[i], payload=False)
            reclaim_shard(root, i); already += 1
        else:
            validate_shard(root, identity, i, count, first[i], last[i], payload=True)
            pending.append(i)
        childbase += int(children[i]); rowbase += int(count)
    if childbase != index['children'] or rowbase != index['rows']:
        raise RuntimeError('Assembly ranges fail to cover the final table')
    # Recheck every replacement shard (or its durable assembled destination)
    # before finishing a possibly interrupted retirement of sorted inputs.
    retire_levels(work, config, len(quantities(config)[-1]))
    limit = min(settings(args)[1], scheduler.workers)
    # Sparse disjoint outputs replace a shard's payload before that payload is
    # reclaimed. Only concurrent shards need a second physical copy.
    budget = sum(heapq.nlargest(limit, (24 * int(counts[i]) + (config['size'] + 16) * int(children[i]) + 8 for i in pending)))
    require_space(work, f'size {config["size"]} parallel table assembly working space', budget)
    log(f'SIZE {config["size"]} FINALIZE assembly: committed={already:,}/{len(counts):,}; pending={len(pending):,}; workers={limit}')
    def jobs():
        for i in pending:
            meta = {'op': 'finalize_assemble', 'path': str(assembled_path(root, i)),
                    'checkpoint': assembly_token(identity, index, i), 'expected': expected[i],
                    'command': ['assemble', config['size'], str(shard_path(root, i)), str(building),
                                str(root / 'index/layout.bin'), i, index['parts'], int(counts[i]), int(children[i]),
                                index['rows'], index['children']]}
            yield meta, []
    def assembled(meta, result, arrays):
        accept(meta, result, arrays)
        reclaim_shard(root, meta['expected']['shard'])
    scheduler.map(f'SIZE {config["size"]} parallel final table assembly', jobs(), assembled, limit)
    for i in range(len(counts)):
        item = completed(assembled_path(root, i))
        if item is None or item.get('checkpoint') != assembly_token(identity, index, i):
            raise RuntimeError('Uncommitted assembled shard')
    for name, length in sizes.items():
        checked_file(building / name, length)
    marker = {'rows': index['rows'], 'children': index['children'], 'parents': config['parents'],
              'part_rows': config['part_rows'], 'pairs_layout': 'flat-v1'}
    checkpoint_json(building / 'result.json', marker)
    syncdir(building)
    table = work / 'table'
    os.replace(building, table); syncdir(work)
    checkpoint_json(done(table), marker)
    log(f'SIZE {config["size"]} FINALIZE complete: children={index["children"]:,}; incidences={index["rows"]:,}')
    return marker
