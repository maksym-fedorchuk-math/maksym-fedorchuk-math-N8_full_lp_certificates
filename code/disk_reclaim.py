"""Reclaim only superseded, durably committed disk checkpoints.

No cells, incidences, weights, LP decisions, or support masks are altered.
A merge-level commit precedes deletion of its inputs. Resume starts at that
commit, so intentionally deleted inputs are never regenerated. The final
incidence table and dense parent maps remain available for the whole cascade.
"""
from pathlib import Path
import json
import math
import os
import re
import shutil
import struct
import time
import numpy as np
from anton_cache_core import atomic_json
from storage import completed, done, header_offset, log, syncdir

FORMAT = 'anton-storage-reclaim-v1'


class StorageBudgetError(RuntimeError):
    pass


def read(path):
    return json.loads(Path(path).read_text())


def reserve_bytes():
    value = float(os.environ.get('ANTON_DISK_RESERVE_GIB', '128'))
    if not math.isfinite(value) or value < 0:
        raise ValueError('ANTON_DISK_RESERVE_GIB must be finite and nonnegative')
    return math.ceil(value * (1 << 30))


def require_space(work, label, additional):
    """Filesystem budget only: a site quota can impose a smaller limit."""
    additional = max(0, int(additional))
    free = shutil.disk_usage(work).free
    reserve = reserve_bytes()
    log(f'STORAGE {label}: free={free / 1e12:.3f} TB; '
        f'additional_bound={additional / 1e12:.3f} TB; reserve={reserve / 1e9:.1f} GB')
    if additional and free < additional + reserve:
        raise StorageBudgetError(
            f'Insufficient filesystem space before {label}: need up to '
            f'{additional:,} additional bytes plus {reserve:,} reserve; '
            f'available {free:,}. Committed checkpoints retained. '
            'Free space or move the complete run before resuming. Site quota is separate.')


def quantities(config):
    p, d, size = config['parents'], config['divisors'], config['size']
    per_parent = config.get('active_divisors',d) - size + 1
    if per_parent < 0:raise ValueError('Size exceeds active divisor family')
    batch = max(1, config['generation_rows'] // max(1,per_parent))
    rows = p * per_parent
    counts = [math.ceil(p / batch)]
    while counts[-1] > config['merge_fan_in']:
        counts.append(math.ceil(counts[-1] / config['merge_fan_in']))
    return p, d, size, batch, rows, counts


def checked_file(path, expected):
    path = Path(path)
    if path.is_symlink() or not path.is_file() or path.stat().st_size != expected:
        raise RuntimeError(f'Missing, linked, or truncated checkpoint: {path}; expected {expected} bytes')


def checked_dir(path):
    if Path(path).is_symlink() or not Path(path).is_dir():
        raise RuntimeError(f'Missing or linked checkpoint directory: {path}')


def files_for(work, level, count):
    return [work / f'runs-{level:03d}' / f'{i:08d}.bin' for i in range(count)]


def validate_runs(paths, size, rows):
    total = 0
    started=last=time.monotonic()
    for number,path in enumerate(paths,1):
        marker = completed(path)
        if marker is None or type(marker.get('rows')) is not int or marker['rows'] < 0:
            raise RuntimeError(f'Uncommitted or invalid sorted run: {path}')
        checked_file(path, marker['rows'] * (size + 8))
        total += marker['rows']
        if number%4096==0 and time.monotonic()-last>=30:
            log(f'CHECKPOINT scan: checked={number:,}/{len(paths):,}; rows={total:,}; elapsed={time.monotonic()-started:.1f}s')
            last=time.monotonic()
    if total != rows:
        raise RuntimeError(f'Sorted checkpoint lost incidences: {total} != {rows}')


def write_head(work, name, config, **values):
    atomic_json(work / name, {'format': FORMAT, 'config': config, **values})
    syncdir(work)


def read_head(work, name, config):
    path = work / name
    if not path.exists():
        return None
    item = read(path)
    if item.get('format') != FORMAT or item.get('config') != config:
        raise RuntimeError(f'Reclamation checkpoint identity differs: {path}')
    return item


def remove_directory(path):
    path = Path(path)
    if not path.exists():
        return
    checked_dir(path)
    shutil.rmtree(path)
    syncdir(path.parent)


def retire_levels(work, config, before):
    """Called only after validating the committed replacement."""
    *_, counts = quantities(config)
    reclaimed = []
    for level in range(min(before, len(counts))):
        path = work / f'runs-{level:03d}'
        if path.exists():
            remove_directory(path)
            reclaimed.append(level)
    if reclaimed:
        log(f'RECLAIM size {config["size"]}: retired sorted levels {reclaimed}; '
            'replacement checkpoint committed')


def validate_maps(work, config, table_info):
    p, d, _, _, rows, _ = quantities(config)
    partrows = config['part_rows']
    total = 0
    for part, first in enumerate(range(0, p, partrows)):
        path = work / 'parent-maps' / f'{part}.bin'
        marker = completed(path)
        if marker is None or type(marker.get('incidences')) is not int:
            raise RuntimeError(f'Uncommitted parent map: {path}')
        checked_file(path, min(partrows, p - first) * d * 8)
        total += marker['incidences']
    if total != rows or table_info['rows'] != rows:
        raise RuntimeError('Parent map incidence count differs from source table')


def validate_table(work, config):
    table = work / 'table'
    marker = completed(table)
    if marker is None:
        raise RuntimeError('Final incidence table is not committed')
    checked_dir(table)
    p, d, size, _, rows, _ = quantities(config)
    internal = read(table / 'result.json')
    keys = ('rows', 'children', 'parents', 'part_rows', 'pairs_layout')
    if any(internal.get(k) != marker.get(k) for k in keys):
        raise RuntimeError('Final table commit records disagree')
    c = marker.get('children')
    if type(c) is not int or not 0 <= c <= rows:
        raise RuntimeError('Invalid final child count')
    if marker['rows'] != rows or marker['parents'] != p or marker['part_rows'] != config['part_rows']:
        raise RuntimeError('Final incidence table layout differs')
    for name, length in [('cells.bin', c * size), ('coverage.bin', c * 8),
                         ('offsets.bin', (c + 1) * 8), ('incidence.bin', rows * 8)]:
        checked_file(table / name, length)
    with (table / 'offsets.bin').open('rb') as f:
        first = struct.unpack('<Q', f.read(8))[0]
        f.seek(c * 8)
        last = struct.unpack('<Q', f.read(8))[0]
    if first != 0 or last != rows:
        raise RuntimeError('Final incidence endpoints differ')
    maps_head = read_head(work, 'reclaim-maps.json', config)
    if maps_head is not None:
        if maps_head.get('children') != c or maps_head.get('rows') != rows:
            raise RuntimeError('Parent map reclamation identity differs')
        validate_maps(work, config, marker)
    elif marker.get('pairs_layout')=='flat-v1':
        checked_file(table / 'pairs.bin', rows*16)
    else:
        pairs = table / 'pairs'
        checked_dir(pairs)
        total = 0
        for part in range(math.ceil(p / config['part_rows'])):
            path = pairs / f'{part}.bin'
            if path.is_symlink() or not path.is_file() or path.stat().st_size % 16:
                raise RuntimeError(f'Missing or truncated incidence partition: {path}')
            total += path.stat().st_size
        if total != rows * 16:
            raise RuntimeError('Final incidence partitions lost records')
    return marker


def accept_disk(meta, result, arrays):
    if arrays or completed(meta['path']) is None:
        raise RuntimeError('Disk task did not commit its result')


def list_inputs(path, inputs):
    if any('\n' in str(p) for p in inputs):
        raise ValueError('Newlines in checkpoint paths are unsupported')
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(''.join(str(p) + '\n' for p in inputs))
    return path


def ensure_table(work, config, parents, weights_path, args, scheduler):
    """Adopt old checkpoints, then advance one durable sorted level at a time."""
    work = Path(work)
    p, d, size, batch, rows, counts = quantities(config)
    table = work / 'table'
    head = read_head(work, 'reclaim-merge.json', config)
    # Recover either legacy or parallel finalization's rename-before-marker.
    if table.is_dir() and not done(table).exists() and (table/'result.json').is_file():
        atomic_json(done(table),read(table/'result.json'));syncdir(work)
    if completed(table) is not None:
        marker = validate_table(work, config)
        write_head(work, 'reclaim-merge.json', config, kind='table', rows=rows)
        retire_levels(work, config, len(counts))
        remove_directory(work/'parallel-finalize')
        return marker
    if head is not None and head.get('kind') == 'table':
        raise RuntimeError('Previously committed final table is missing; refusing to regenerate from deleted inputs')
    if head is not None and head.get('kind')=='shards':
        from parallel_finalize import assemble_table
        if head.get('rows')!=rows:
            raise RuntimeError('Finalization shard checkpoint row count differs')
        # A crash during sorted-input retirement can leave only part of an
        # old level. The committed shard/index checkpoint now owns the data.
        from parallel_finalize import validate_plan,validate_index
        root=work/'parallel-finalize';identity=read(root/'config.json')
        if identity.get('config')!=config:raise RuntimeError('Shard checkpoint layout differs')
        plan,*_=validate_plan(root,identity);validate_index(root,identity,plan)
        marker=assemble_table(work,config,args,scheduler)
        validate_table(work,config)
        write_head(work,'reclaim-merge.json',config,kind='table',rows=rows)
        remove_directory(root)
        return marker
    if head is None:
        # Old releases retained all levels. Adopt the furthest fully committed
        # one before checking the budget or attempting any regeneration.
        for candidate in reversed(range(len(counts))):
            candidates = files_for(work, candidate, counts[candidate])
            if all(done(path).is_file() for path in candidates):
                validate_runs(candidates, size, rows)
                write_head(work, 'reclaim-merge.json', config, kind='runs', level=candidate, rows=rows)
                head = read_head(work, 'reclaim-merge.json', config)
                break
    if head is None:
        level = 0
        paths = files_for(work, level, counts[level])
        (work / 'runs-000').mkdir(exist_ok=True)
        already = 0
        missing = []
        scan_start=scan_last=time.monotonic()
        for j, path in enumerate(paths):
            marker = completed(path)
            if marker is None:
                missing.append(j)
            else:
                a, b = j * batch, min((j + 1) * batch, p)
                expected = (b - a) * (config.get('active_divisors',d) - size + 1)
                if marker.get('rows') != expected or marker.get('parent_start') != a or marker.get('parents') != b - a:
                    raise RuntimeError(f'Generation batch identity differs: {path}')
                checked_file(path, expected * (size + 8))
                already += expected
            if (j+1)%4096==0 and time.monotonic()-scan_last>=30:
                log(f'CHECKPOINT size {size} generation scan: checked={j+1:,}/{len(paths):,}; '
                    f'preserved={j+1-len(missing):,}; elapsed={time.monotonic()-scan_start:.1f}s')
                scan_last=time.monotonic()
        require_space(work, f'size {size} remaining generation', (rows - already) * (size + 8))
        log(f'SIZE {size}: preserved generation batches={len(paths) - len(missing):,}; '
            f'remaining={len(missing):,}; total={len(paths):,}')
        def jobs():
            parent_weights=np.load(weights_path,mmap_mode='r',allow_pickle=False)
            for j in missing:
                a, b = j * batch, min((j + 1) * batch, p)
                yield {'op': 'generate', 'start': a, 'path': str(paths[j])}, [np.asarray(parents[a:b]),np.asarray(parent_weights[a:b])]
        generation_stats={'raw_extensions':0,'canonical_representatives':0,'parent_automorphism_calls':0}
        def accept_generation(meta,result,arrays):
            accept_disk(meta,result,arrays)
            phases=result.get('phase_seconds',{})
            for key in generation_stats:generation_stats[key]+=int(phases.get(key,0))
        def generation_progress():
            return ', '.join(f'{key}={value:,}' for key,value in generation_stats.items())
        scheduler.map(f'SIZE {size} generate/sort', jobs(), accept_generation,progress=generation_progress)
        validate_runs(paths, size, rows)
        write_head(work, 'reclaim-merge.json', config, kind='runs', level=0, rows=rows)
    else:
        level = head.get('level')
        if head.get('kind') != 'runs' or type(level) is not int or not 0 <= level < len(counts) or head.get('rows') != rows:
            raise RuntimeError('Invalid sorted-level reclamation checkpoint')
        paths = files_for(work, level, counts[level])
        validate_runs(paths, size, rows)
        retire_levels(work, config, level)
        log(f'SIZE {size}: resume committed sorted level {level}; runs={len(paths):,}; rows={rows:,}')
    if args.stop_after_phase == 'generate':
        return None
    while len(paths) > args.merge_fan_in:
        next_level = level + 1
        outdir = work / f'runs-{next_level:03d}'
        outdir.mkdir(exist_ok=True)
        outputs = files_for(work, next_level, counts[next_level])
        committed_bytes = 0
        for path in outputs:
            marker = completed(path)
            if marker is not None:
                checked_file(path, marker['rows'] * (size + 8))
                committed_bytes += marker['bytes']
        if committed_bytes > rows * (size + 8):
            raise RuntimeError('Partial merge contains too many records')
        require_space(work, f'size {size} merge {next_level}', rows * (size + 8) - committed_bytes)
        def jobs():
            for j, a in enumerate(range(0, len(paths), args.merge_fan_in)):
                output = outputs[j]
                if completed(output) is None:
                    inputs = list_inputs(outdir / f'{j:08d}.inputs', paths[a:a + args.merge_fan_in])
                    yield {'op': 'merge', 'path': str(output),
                           'command': ['merge', size, str(inputs), '@OUTPUT@']}, []
        scheduler.map(f'SIZE {size} external merge {next_level}', jobs(), accept_disk, args.io_workers)
        validate_runs(outputs, size, rows)
        write_head(work, 'reclaim-merge.json', config, kind='runs', level=next_level, rows=rows)
        retire_levels(work, config, next_level)
        paths, level = outputs, next_level
    from parallel_finalize import prepare_shards,assemble_table
    # An incomplete old serial table can be reconstructed from the validated
    # sorted head; committed legacy tables were already adopted above.
    if (work/'table.partial').exists():remove_directory(work/'table.partial')
    prepare_shards(work,config,paths,weights_path,args,scheduler)
    write_head(work,'reclaim-merge.json',config,kind='shards',rows=rows)
    marker=assemble_table(work,config,args,scheduler)
    validate_table(work,config)
    write_head(work,'reclaim-merge.json',config,kind='table',rows=rows)
    remove_directory(work/'parallel-finalize')
    return marker


def reclaim_pairs(work, config, marker):
    """The dense parent maps plus reverse incidences replace these temporary pairs."""
    work = Path(work)
    validate_maps(work, config, marker)
    write_head(work, 'reclaim-maps.json', config, children=marker['children'], rows=marker['rows'])
    pairs = work / 'table' / 'pairs'
    if pairs.exists():
        remove_directory(pairs)
        log(f'RECLAIM size {config["size"]}: temporary parent/child pairs retired; '
            'dense maps and reverse incidences retained')
    flat=work/'table/pairs.bin'
    if flat.exists():
        checked_file(flat,marker['rows']*16)
        flat.unlink();syncdir(flat.parent)
        log(f'RECLAIM size {config["size"]}: flat parent/child pairs retired; dense maps and reverse incidences retained')


def checkpoint_wave(work, previous, config, children, words):
    """Keep the latest committed wave and summaries; retire superseded wave payloads."""
    work, previous = Path(work), Path(previous)
    state = read(previous / 'state.json')
    number = state.get('wave')
    if type(number) is not int or previous.name != f'wave-{number:05d}':
        raise RuntimeError('Invalid cascade checkpoint name')
    p = config['parents']
    for name, length in [('alive.bin', children), ('dead.bin', p), ('known.bin', p),
                         ('needed.bin', p * words * 8), ('pending.bin', p)]:
        checked_file(previous / name, length)
    if not 0 <= state['pending'] <= p or not 0 <= state['dead'] <= p or not 0 <= state['alive'] <= children:
        raise RuntimeError('Invalid cascade checkpoint counts')
    old = read_head(work, 'reclaim-wave.json', config)
    if old is not None and (old['wave'] > number or old['children'] != children or old['words'] != words):
        raise RuntimeError('Latest committed cascade checkpoint is missing or differs')
    write_head(work, 'reclaim-wave.json', config, wave=number, children=children, words=words)
    history = work / 'wave-history'
    history.mkdir(exist_ok=True)
    for path in sorted(work.iterdir()):
        m = re.fullmatch(r'wave-(\d{5})', path.name)
        if m and int(m[1]) < number:
            record = history / f'{m[1]}.json'
            # A prior cleanup can have removed state.json before interruption.
            if (path / 'state.json').exists():
                atomic_json(record, read(path / 'state.json'))
                syncdir(history)
            elif not record.exists():
                raise RuntimeError(f'No summary for retired cascade checkpoint: {path}')
            remove_directory(path)
        m = re.fullmatch(r'support-(\d{5})', path.name)
        if m and int(m[1]) <= number:
            remove_directory(path)
    log(f'RECLAIM size {config["size"]}: cascade wave {number} committed; older payloads retired')


def latest_wave(work, config, children, words):
    work = Path(work)
    head = read_head(work, 'reclaim-wave.json', config)
    if head is not None and not (work / f'wave-{head["wave"]:05d}').is_dir():
        raise RuntimeError('Committed cascade head is missing; refusing to restart the cascade')
    waves = sorted(x for x in work.glob('wave-[0-9][0-9][0-9][0-9][0-9]') if x.is_dir())
    if not waves:
        return None
    selected = waves[-1]
    checkpoint_wave(work, selected, config, children, words)
    return selected
