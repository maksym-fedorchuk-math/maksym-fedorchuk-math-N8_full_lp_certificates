"""Critical decisions and their durable one-to-one correspondence with stage rows."""
import json
import os
import time
import zlib

import numpy as np
from anton_cache_core import certify_complementary, verify_critical
from storage import log

FULL = 'full-complementary-lp'
LOOKUP = 'catalogue-membership'
FILENAME = 'critical-certificates.jsonl'


class CriticalClassifier:
    def __init__(self, oracle, policy, catalogue):
        self.oracle = oracle
        self.policy = policy
        self.catalogue = catalogue
        self.proofs = []

    def critical(self, cell):
        key = tuple(map(int, cell))
        stats = self.oracle.stats
        stats['critical_calls'] += 1
        if self.policy == FULL:
            start = time.perf_counter()
            _, proposal, _ = self.oracle.model.solve(key)
            stats['full_lp_seconds'] += time.perf_counter() - start
            stats['complement_lp_calls'] += 1
            record = certify_complementary(self.oracle.g, key, proposal)
            if record['kind'] == 'NOT_CRITICAL':
                return False
        elif self.policy == LOOKUP:
            record = self.catalogue.get(key)
            if record is None:
                return False
            stats['critical_catalogue'] += 1
        else:
            raise ValueError(f'Unknown criticality policy {self.policy}')
        self.proofs.append(record)
        stats['critical_certificates'] += 1
        return True


def verify_row(g, record, cell):
    if (record.get('kind') != 'farkas' or record.get('cell') != cell
            or not verify_critical(g, record)):
        raise ValueError(f'Invalid integer critical certificate for {cell}')


def accept_batch(table, start, info, arrays, cells, coverage, g, policy, dtype):
    flags, payload = arrays
    rows = flags.reshape(-1).view(dtype)
    size = cells.shape[1]
    covered = coverage[start:start+len(rows)] == rows['weight'] * np.uint64(size)
    status = rows['status']
    if np.any(status > 2) or not np.array_equal(covered, status != 0):
        raise ValueError('Classification disagrees with all-parent coverage')
    count = int(np.sum(covered))
    calls = info['stats'].get('complement_lp_calls', 0)
    if info['covered'] != count or calls != (count if policy == FULL else 0):
        raise ValueError('Unexpected number of full complementary solves')
    proofs = json.loads(zlib.decompress(payload)) if payload.size else []
    rejected = np.flatnonzero(status == 1)
    if not (len(proofs) == len(rejected) == info['critical'] == info['stats'].get('critical_certificates', 0)):
        raise ValueError('A critical decision is missing its proof')
    for record, j in zip(proofs, rejected):
        verify_row(g, record, cells[start + j].tolist())
    # The fsynced classification journal is also the commit record for the proofs.
    table.commit(start, flags, dict(info, critical_proofs=proofs))


def export_proofs(journal, stage, g, summary):
    """Stream records in critical.npy order even if ranks completed out of order."""
    critical = np.load(stage/'critical.npy', mmap_mode='r', allow_pickle=False)
    expected = summary['counts']['critical']
    if len(critical) != expected:
        raise ValueError('Critical export length mismatch')
    with journal.open('rb') as infile, (stage/FILENAME).open('w') as outfile:
        offsets = []
        while True:
            offset = infile.tell()
            line = infile.readline()
            if not line:
                break
            entry = json.loads(line)
            if entry['stats']['critical_proofs']:
                offsets.append((entry['start'], offset))
        i = 0
        for _, offset in sorted(offsets):
            infile.seek(offset)
            for record in json.loads(infile.readline())['stats']['critical_proofs']:
                verify_row(g, record, critical[i].tolist())
                outfile.write(json.dumps(record, separators=(',', ':')) + '\n')
                i += 1
        if i != expected:
            raise ValueError('Critical proof export incomplete')
        outfile.flush()
        os.fsync(outfile.fileno())
    stats = summary['classification_profile']['oracle_stats']
    log(f"SIZE {summary['size']} criticality: covered={summary['counters'][3]:,}; "
        f"full_LP_calls={stats.get('complement_lp_calls', 0):,}; integer_certificates={expected:,}")
