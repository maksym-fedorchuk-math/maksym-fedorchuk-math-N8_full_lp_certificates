"""Check job 3608536's signed matrix, indexed LP witnesses and stage accounting.

Usage: python verify_critical.py RUN [--lean-data OUTPUT]
Only the manifest, published arrays/JSON, and recorded file bytes are read.
"""
import argparse
import ast
from collections import Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path

import numpy as np


EXPECTED = [0, 0, 5, 7, 12, 55, 225, 733, 2839, 41, 9, 1, 2]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def load(path):
    return json.loads(path.read_text())


def digest(x):
    return hashlib.sha256(json.dumps(x, separators=(',', ':'), sort_keys=True).encode()).hexdigest()


def subsets(side):
    for k in range(len(side)+1):
        yield from combinations(side, k)


def geometry(run, manifest):
    sides = [b for k in range(2, 7) for b in combinations(range(7), k)]
    complements = [tuple(j for j in range(8) if j not in b) for b in sides]
    index = {b:i for i, pair in enumerate(zip(sides, complements)) for b in pair}
    div = load(run/'divisors.json')
    geom = manifest['geometry']
    require(div['N'] == geom['N'] == 8 and div['index_origin'] == 0 and
            div['distinguished_point'] == 7 and div['ndivisors'] == 119 and
            geom['scheme'] == div['scheme'] and digest(sides) == div['table_sha256'] == geom['divisor_sha256'],
            'Divisor metadata')
    require(div['divisors'] == [dict(index=i, side=list(s), complement=list(complements[i]))
                                for i,s in enumerate(sides)] and
            div['side_to_index'] == {','.join(map(str,s)):i for s,i in index.items()}, 'Divisor order')
    # The order is fixed by the immutable signed-matrix hash. Recreate the order
    # by partitioning each candidate side and its complement in size-lex order.
    curves = []
    seen = set()
    for side in sides:
        other = tuple(j for j in range(7) if j not in side)
        for a in subsets(side[:-1]):
            if not a:
                continue
            b = tuple(j for j in side if j not in a)
            for c in subsets(other):
                if not c:
                    continue
                d = tuple(j for j in (*other,7) if j not in c)
                curve = tuple(sorted((a,b,c,d)))
                if curve not in seen:
                    curves.append(curve)
                    seen.add(curve)
    rows = []
    for a,b,c,d in curves:
        row = Counter(index[tuple(sorted(a+x))] for x in (b,c,d))
        row.subtract(index[x] for x in (a,b,c,d) if len(x) >= 2)
        rows.append(sorted((i,v) for i,v in row.items() if v))
    require(len(rows) == 1701 and digest([[(i,-s) for i,s in r] for r in rows]) == geom['matrix_sha256'],
            'F-curve matrix hash')
    # In this run the last of the 21 pairs is the reference pair.
    pairs = sides[:21]
    K = [[int(set(p) <= set(s)) - int(set(pairs[-1]) <= set(s)) for p in pairs[:-1]] for s in sides]
    saved = load(run/'support-proofs/geometry.json')
    require(saved['format'] == manifest['support_proof_format'] and saved['geometry'] == geom
            and saved['K'] == K and digest(K) == manifest['kernel_sha256'], 'Kernel geometry')
    require(all(sum(v*K[i][j] for i,v in r) == 0 for r in rows for j in range(20)), 'F K differs from zero')
    return [[sum(1<<j for j in b) for b in curve] for curve in curves], rows


def witness(rows, rec, cell):
    require(rec['cell'] == cell and rec['kind'] == 'farkas' and cell == sorted(set(cell))
            and all(type(i) is int and 0 <= i < 119 for i in rec['cell']), 'Critical cell mismatch')
    weights = rec['weights']
    require(weights and all(type(i) is int and 0 <= i < 1701 and type(v) is int and v > 0 for i,v in weights)
            and len({i for i,v in weights}) == len(weights), 'Invalid F-curve weights')
    vector = [0]*119
    for j,w in weights:
        for i,sign in rows[j]:
            vector[i] += sign*w
    require(any(vector) and all(v <= 0 for i,v in enumerate(vector) if i not in cell),
            'Off-cell sign or nonzero curve failure')


def array(path, shape, dtype):
    a = np.load(path, mmap_mode='r', allow_pickle=False)
    require(a.shape == shape and a.dtype == np.dtype(dtype), f'Array shape/type {path}')
    return a


def check(run, output):
    manifest = load(run/'manifest.json')
    status = load(run/'status.json')
    require(manifest['critical_policy'] == status['critical_policy'] == 'full-complementary-lp'
            and manifest['support_test'] == status['support_test'] == 'anchored'
            and manifest['cyclic_shortcut'] is False and manifest['rank_rejection'] is False
            and manifest['good_divisors'] == list(range(119)), 'Unexpected job modes')
    require((run/'run-modes').read_text().splitlines() == ['anchored','full-complementary-lp'],
            'Recorded modes disagree')
    for name, h in manifest['sources'].items():
        require(hashlib.sha256((run/'code'/name).read_bytes()).hexdigest() == h, f'Source identity {name}')
    parts, rows = geometry(run, manifest)
    print(f"Matched run geometry hashes, 119 partition indices, 1701 signed rows, 20 pair equations and {len(manifest['sources'])} source hashes.")
    print('Full complementary LP; anchored support; cyclic shortcut and preliminary rank rejection off.')
    init = load(run/'initial/state.json')
    require(init['frontier'] == 1 and init['size'] == 0 and not init['cumulative_counts'],
            'Initial metadata')
    for name,h in init['sha256'].items():
        require(hashlib.sha256((run/'initial'/name).read_bytes()).hexdigest() == h,'Initial checksum')
    array(run/'initial/frontier.npy', (1,0), 'uint8')
    require(array(run/'initial/weights.npy', (1,), 'int64').tolist() == [1], 'Initial orbit weight')
    dirs = [f'size-{s:03}' for s in range(1, 14)]
    require(sorted(p.name for p in run.glob('size-[0-9][0-9][0-9]') if p.is_dir()) == dirs,
            'Expected thirteen published stages')
    cdead = ccritical = ntested = nfront = 0
    prev = 1
    stages = []
    print('size  full_LP_calls  critical_witnesses  dead_parents  frontier')
    for s, name in enumerate(dirs,1):
        root = run/name
        q = load(root/'summary.json')
        c = q['counters']
        stats = q['classification_profile']['oracle_stats']
        covered, retained, frontier = c[3], c[4], q['frontier']
        nc,nd = q['counts']['critical'], q['counts']['deadends']
        require(q['size'] == s and nc == EXPECTED[s-1] and q['counts']['maximal'] == 0 and
                c[0] == c[1] == prev*(120-s) and 0 <= frontier <= retained == covered-nc and
                covered <= c[2] <= c[0] and c[5] == c[6] == frontier and nd <= prev and
                stats.get('critical_calls',0) == stats.get('complement_lp_calls',0) == covered and
                stats.get('critical_certificates',0) == nc and q['classification_profile']['completed_rows'] == c[2]
                and q['classification_profile']['total_rows'] == c[2], f'Stage accounting {s}')
        prev = frontier
        array(root/'frontier.npy', (frontier,s), 'uint8')
        array(root/'weights.npy', (frontier,), 'int64')
        array(root/'deadends.npy', (nd,s-1), 'uint8')
        array(root/'maximal.npy', (0,s-1), 'uint8')
        cells = array(root/'critical.npy', (nc,s), 'uint8').tolist()
        records = [json.loads(line) for line in (root/'critical-certificates.jsonl').read_text().splitlines()]
        require(len(records) == len(cells) == len({tuple(c) for c in cells}), 'Missing or duplicated cell')
        for rec,cell in zip(records,cells):
            witness(rows,rec,cell)
        stages.append(records)
        ccritical += nc
        cdead += nd
        ntested += covered
        nfront += frontier
        require(q['cumulative_counts'] == dict(maximal_lp_critical=0,maximal_lp_noncritical=0,
                critical=ccritical,deadends=cdead,maximal=0), f'Cumulative counts {s}')
        print(s, covered, nc, nd, frontier)
    exported = [ast.literal_eval(line) for line in (run/'critical.dat').read_text().splitlines()]
    require(exported == [tuple(r['cell']) for records in stages for r in records], 'critical.dat disagrees')
    require(status['outcome'] == 'FRONTIER_EXHAUSTED' and status['frontier'] == prev == 0
            and status['absence_search_completed'] is True and status['no_counterexample_found'] is True
            and status['cumulative_counts'] == q['cumulative_counts'] and status['N'] == 8
            and Path(status['last_frontier_file']).parts[-2:] == ('size-013','frontier.npy'), 'Final status')
    require((ntested,ccritical,cdead,nfront) == (146206374,3929,14009192,15500971), 'Total counts')
    print(f'Totals: {ntested} recorded covered calls, {ccritical} exact critical witnesses, {cdead} recorded dead parents, {nfront} frontier entries.')
    if output:
        output.write_text(json.dumps(dict(curves=parts,stages=stages), separators=(',', ':'))+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run',type=Path)
    parser.add_argument('--lean-data',type=Path)
    a = parser.parse_args()
    check(a.run,a.lean_data)
