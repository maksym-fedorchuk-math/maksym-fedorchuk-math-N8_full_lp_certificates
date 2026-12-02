#!/usr/bin/env python3
"""Verify published critical certificates with integer arithmetic."""
import argparse
import json
import sys
from pathlib import Path

import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'code'))
from anton_cache_core import Geometry
from critical_proofs import FILENAME, FULL, LOOKUP, verify_row


def verify(run):
    manifest = json.loads((run/'manifest.json').read_text())
    g = Geometry(manifest['geometry']['N'], prepare_cycles=False)
    policy = manifest['critical_policy']
    if g.manifest != manifest['geometry'] or policy not in (FULL, LOOKUP):
        raise ValueError('Unknown run geometry or policy')
    stages = sorted(run.glob('size-[0-9][0-9][0-9]'))
    if not stages:
        raise ValueError('No published stages to verify')
    total = 0
    for stage in stages:
        summary = json.loads((stage/'summary.json').read_text())
        cells = np.load(stage/'critical.npy', mmap_mode='r', allow_pickle=False)
        if cells.shape != (summary['counts']['critical'], summary['size']) or cells.dtype != np.uint8:
            raise ValueError(f'Invalid critical-cell export in {stage}')
        stats = summary['classification_profile']['oracle_stats']
        covered = summary['counters'][3]
        if (stats.get('complement_lp_calls',0) != (covered if policy==FULL else 0)
                or stats.get('critical_certificates',0) != len(cells)):
            raise ValueError(f'Classification accounting differs in {stage}')
        with (stage/FILENAME).open() as records:
            for cell in cells:
                verify_row(g, json.loads(next(records)), cell.tolist())
            if records.read(1):
                raise ValueError(f'Extra proof records in {stage}')
        total += len(cells)
        print(f"size {summary['size']}: {covered:,} covered, {len(cells):,} critical proofs verified")
    return total


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    print(f'Total verified: {verify(parser.parse_args().run):,}')
