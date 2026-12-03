"""Index the integer separators in the SQLite records for the Lean replay."""
import argparse
import json
from pathlib import Path
import sqlite3
import zlib

import numpy as np


def extract(run, state, target):
    target.mkdir(parents=True, exist_ok=True)
    vectors = {}
    mask64 = (1 << 64) - 1
    for k in range(13):
        folder = 'initial' if k == 0 else f'size-{k:03}'
        parents = np.load(run/folder/'frontier.npy', mmap_mode='r', allow_pickle=False)
        waves = np.load(state/f'wave-{k:03}.npy', mmap_mode='r', allow_pickle=False)
        extras = np.load(state/f'extra-{k:03}.npy', mmap_mode='r', allow_pickle=False)
        ids = np.zeros(len(parents), dtype='<u4')
        db = (run/'support-proofs'/f'parents-{k:03}.sqlite').resolve().as_uri()
        with sqlite3.connect(db+'?mode=ro&immutable=1', uri=True) as con:
            for wave, blob in con.execute('SELECT wave,records FROM batches ORDER BY wave,start'):
                batch = json.loads(zlib.decompress(blob))
                if not batch:
                    continue
                index, cells, low, high, vecs = [], [], [], [], []
                for i, cell, mask, kind, z in batch:
                    if kind != 'dead' or len(z) != 20 or not all(type(v) is int for v in z):
                        raise ValueError('Unexpected witness')
                    index.append(i)
                    cells.append(cell)
                    num = int(mask, 16)
                    low.append(num & mask64)
                    high.append(num >> 64)
                    vecs.append(vectors.setdefault(tuple(z), len(vectors)+1))
                if (len(set(index)) != len(index) or min(index)<0 or max(index)>=len(parents)
                    or ids[index].any() or not np.all(waves[index] == wave)
                    or not np.array_equal(parents[index], cells)
                    or not np.array_equal(extras[index,0], np.asarray(low, dtype='<u8'))
                    or not np.array_equal(extras[index,1], np.asarray(high, dtype='<u8'))):
                    raise ValueError(f'Source disagreement at size {k}, wave {wave}')
                ids[index] = vecs
        if not np.array_equal(ids!=0, waves!=0):
            raise ValueError(f'Missing separators at size {k}')
        ids.tofile(target/f'vector-{k:03}.bin')
        print(f'parent size {k}: {np.count_nonzero(ids)} records, {len(vectors)} distinct vectors so far',flush=True)
    (target/'vectors.json').write_text(json.dumps(list(vectors),separators=(',',':'))+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ['run','wave_state','output']:
        parser.add_argument(arg,type=Path)
    a = parser.parse_args()
    extract(a.run,a.wave_state,a.output)
