"""Certify complementary-LP criticality of exported maximal parent cells."""
import argparse
import fcntl
import json
import os
from pathlib import Path

import numpy as np
from anton_cache_core import Geometry, ComplementLP, certify_complementary, verify_critical
from storage import log, syncdir

POLICY = 'exact-complementary-lp-v1'


def check_record(g, record, cell, index):
    if record['row'] != index or record['cell'] != cell:
        raise ValueError(f'Maximal proof does not match exported row {index}')
    if record['kind'] == 'farkas' and verify_critical(g, record):
        return 'critical'
    if record['kind'] == 'NOT_CRITICAL' and g.valid_point(record['point'], cell):
        return 'noncritical'
    raise ValueError(f'Invalid complementary-LP certificate for maximal row {index}')


def review_stage(stage, summary, g):
    """Recheck the durable prefix and append exact decisions for remaining rows."""
    expected = summary['counts']['maximal']
    counts = {'critical': 0, 'noncritical': 0}
    cells = np.load(stage/'maximal.npy', mmap_mode='r', allow_pickle=False)
    if cells.shape != (expected, summary['size']-1) or cells.dtype != np.uint8:
        raise ValueError(f'Maximal export disagrees with {stage}/summary.json')
    if not expected:
        return counts
    report = stage/'maximal-criticality.jsonl'
    with report.open('a+b') as out:
        fcntl.flock(out, fcntl.LOCK_EX)
        syncdir(stage)
        out.seek(0)
        index = 0
        for line in iter(out.readline, b''):
            if not line.endswith(b'\n'):
                # Discard only a torn final record from an interrupted write.
                out.truncate(out.tell()-len(line))
                break
            if index >= expected:
                raise ValueError(f'Surplus proof records in {report}')
            outcome = check_record(g, json.loads(line), cells[index].tolist(), index)
            counts[outcome] += 1
            index += 1
        model = ComplementLP(g, 'scipy') if index < expected else None
        for i in range(index, expected):
            cell = cells[i].tolist()
            if any(j >= g.d for j in cell) or sorted(set(cell)) != cell:
                raise ValueError(f'Invalid maximal at {stage}, row {i}')
            _, proposal, _ = model.solve(cell)
            record = certify_complementary(g, cell, proposal)
            record['row'] = i
            outcome = check_record(g, record, cell, i)
            out.write((json.dumps(record, separators=(',',':'))+'\n').encode())
            out.flush()
            os.fsync(out.fileno())
            counts[outcome] += 1
    log(f'MAXIMAL CHECK parent size {summary["size"]-1}: checked={expected:,}; '
        f'LP-critical={counts["critical"]:,}; LP-noncritical={counts["noncritical"]:,}; proofs={report}')
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    args = parser.parse_args()
    manifest = json.loads((args.run/'manifest.json').read_text())
    g = Geometry(manifest['geometry']['N'], prepare_cycles=False)
    if g.n != 8 or g.manifest != manifest['geometry']:
        raise ValueError('N=8 geometry mismatch')
    totals = {'critical': 0, 'noncritical': 0}
    stages = sorted(args.run.glob('size-[0-9][0-9][0-9]/summary.json'))
    for path in stages:
        summary = json.loads(path.read_text())
        counts = review_stage(path.parent, summary, g)
        for name, count in counts.items():
            totals[name] += count
    log(f'MAXIMAL CHECK COMPLETE: published stages={len(stages)}; LP-critical={totals["critical"]:,}; '
        f'LP-noncritical={totals["noncritical"]:,}')


if __name__ == '__main__':
    main()
