"""Match the rewritten Section 6 table against two jobs and the archived Lean computation.

Usage: python check_table.py STAGE_COUNTS_CSV REPLAY_DIRECTORY CLUSTER_TRANSCRIPT
Scientific inputs are read only. No LP solver is needed.
"""
import argparse
import csv
import hashlib
import json
import re
from pathlib import Path

import numpy as np


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


def check(source, audit, transcript):
    def require(ok, context):
        if not ok:
            raise ValueError(context)

    run = audit / 'run'
    with source.open(newline="") as stream:
        table = csv.DictReader(stream)
        columns = ["size", "covered", "critical", "dead_parents", "frontier", "with_design"]
        require(table.fieldnames == columns, "Expected stage count columns")
        records = list(table)
    sizes = [record["size"] for record in records]
    rows = [tuple(int(record[key]) for key in columns[1:]) for record in records]
    require(sizes == [str(i) for i in range(1,14)] + ['Total'], 'Table sizes')
    path_hashes = json.loads((audit/'input-sha256.json').read_text())
    total_bytes = 0
    for name, digest in sorted(path_hashes.items()):
        f = run/name
        require(sha(f) == digest, f'Inventory checksum {f}')
        total_bytes += f.stat().st_size
    require((len(path_hashes), total_bytes) == (572, 908826080), 'Inventory scope')
    print(f'{len(path_hashes)} archived files matched the audit SHA-256 inventory ({total_bytes} bytes).')

    m = json.loads((run/'manifest.json').read_text())
    require(m['critical_policy'] == 'full-complementary-lp' and m['support_test'] == 'anchored'
            and m['cyclic_shortcut'] is False and m['rank_rejection'] is False, 'Run settings')
    record = transcript.read_text()
    pattern = (r'FRONTIER PBD size (\d+): checked=([\d,]+); with_PBD=(\d+); '
               r'full_support=(\d+); proper_subset_only=(\d+)')
    def parse_numbers(row):
        return tuple(int(i.replace(',','')) for i in row)
    cluster = [parse_numbers(r) for r in re.findall(pattern,record)]
    completeness = [parse_numbers(r) for r in re.findall(
        r'Frontier PBD size (\d+): complete;[^\n]*checked=([\d,]+)/([\d,]+)',record)]
    require(len(cluster) == len(completeness) == 13 and
            'FRONTIER PBD AUDIT COMPLETE: sizes=1..13; checked=15,500,971; with_PBD=0;' in record and
            'RUN END 2026-12-03T00:56:57Z | exit=0' in record, 'Cluster completion')
    lean = [tuple(map(int, r.split())) for r in (audit/'frontiers/frontier-lean.txt').read_text().splitlines()
            if re.match(r'^\d+\s',r)]
    require(len(lean)==13, 'Lean frontier scope')
    print('size covered critical dead frontier with_design pair_cover_mod2_checked')
    for k, table in enumerate(rows[:-1], 1):
        folder = run/f'size-{k:03}'
        summ = json.loads((folder/'summary.json').read_text())
        lp = summ['classification_profile']['oracle_stats']
        covered = summ['counters'][3]
        require(lp.get('complement_lp_calls',0)==lp.get('critical_calls',0)==covered, f'LP size {k}')
        rep = np.load(folder/'frontier.npy', allow_pickle=False, mmap_mode='r')
        crit = np.load(folder/'critical.npy', allow_pickle=False, mmap_mode='r')
        dead = np.load(folder/'deadends.npy', allow_pickle=False, mmap_mode='r')
        require(rep.shape==(summ['frontier'],k) and crit.shape==(summ['counts']['critical'],k)
                and dead.shape==(summ['counts']['deadends'],k-1), f'Archive shapes at size {k}')
        _, num, positive, full, proper = cluster[k-1]
        require(cluster[k-1][0] == lean[k-1][0] == k and completeness[k-1] == (k,num,num) and
                num == len(rep) == lean[k-1][1] and positive == full + proper == lean[k-1][3] == 0,
                f'Cluster or Lean size {k}')
        derived = (covered, len(crit), len(dead), len(rep), positive)
        require(derived == table, f'Table size {k}')
        print(k, *derived, lean[k-1][2])
    require(rows[-1] == tuple(map(sum,zip(*rows[:-1]))), 'Grand totals')
    require(sum(r[2] for r in lean)==2426,'Lean pair coverage')
    print('Total', *rows[-1], 2426)
    print('All 65 numerical stage entries and all 5 total entries agree.')
    print('Stage counts SHA256',sha(source))
    print('Cluster transcript SHA256',sha(transcript))
    print('Input inventory SHA256',sha(audit/'input-sha256.json'))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for name in ['source','audit','transcript']:
        ap.add_argument(name,type=Path)
    args=ap.parse_args()
    check(args.source,args.audit,args.transcript)
