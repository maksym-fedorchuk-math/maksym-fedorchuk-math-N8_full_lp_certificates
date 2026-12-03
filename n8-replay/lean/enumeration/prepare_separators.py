"""Give each archived pair-covering cell one integral positive separator.

Usage: python prepare_separators.py RUN OUT
No floating point arithmetic or LP solver is used. Each row is checked on its
actual pair incidences before reporting it. OUT is the JSON input for Lean.
"""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sys

import numpy as np
from sympy import Matrix, ones


def incidences():
    sides = [set(c) for k in range(2, 7) for c in combinations(range(7), k)]
    marks = set(range(8))
    tables = []
    for root in sorted(marks):
        pairs = list(combinations(sorted(marks - {root}), 2))
        blocks = [marks - s if root in s else s for s in sides]
        table = np.array([[int(i in b and j in b) for i, j in pairs] for b in blocks],
                         dtype=np.int64)
        tables.append(table)
    powers = (1 << np.arange(21, dtype=np.uint32))
    return [(table.astype(np.uint32) @ powers) for table in tables], tables[-1]


def separator(inc):
    k = len(inc)
    diff = inc[:, 1:] - inc[:, :1]
    basis, cols = {}, []
    for j, col in enumerate(diff.T):
        b = sum((int(t) % 2) << i for i, t in enumerate(col))
        while b.bit_length() in basis:
            b ^= basis[b.bit_length()]
        if b:
            basis[b.bit_length()] = b
            cols.append(j)
        if len(cols) == k:
            break
    if len(cols) != k:
        raise ValueError('A pair-covering cell has deficient rank over F2')
    m = Matrix(diff[:, cols].tolist()).to_DM()
    rhs = ones(k, 1).to_DM()
    x, den = m.solve_den(rhs)
    co = [0] * 21
    for j, v in zip(cols, x.to_Matrix(), strict=True):
        co[j+1] = int(v) * (1 if den > 0 else -1)
    co[0] = -sum(co)
    if sum(co) != 0 or not np.all(inc @ co == abs(den)) or den == 0:
        raise ValueError('Invalid integer separator')
    return co


def main(root, output):
    masks, inc = incidences()
    records = []
    manifest = []
    for k in range(1,14):
        name = f'size-{k:03}/frontier.npy'
        f = root/name
        manifest.append(f'{sha256(f.read_bytes()).hexdigest()}  {name}\n')
        a=np.load(f,mmap_mode='r',allow_pickle=False)
        start = len(records)
        for i in range(0,len(a),65536):
            cells = a[i:i+65536]
            for t in masks:
                cells=cells[np.bitwise_or.reduce(t[cells],axis=1)==2**21-1]
                if not len(cells):
                    break
            for cell in cells:
                records.append(dict(cell=cell.tolist(),z=separator(inc[cell])))
        print(k,len(a),len(records)-start,flush=True)
    if (sha256(''.join(manifest).encode()).hexdigest() !=
        '5878bf613e5614be1d5e505af14e22ad4965daba788a6e9481aa54f69ee08ff3'):
        raise ValueError('Frontier hashes differ from job 3608536')
    if len(records)!=2426:
        raise ValueError('Expected 2,426 concrete separators')
    output.write_text(json.dumps(records,separators=(',',':'))+'\n')
    print(f'{len(records)} integral positive separators; largest |entry| =',
          max(abs(c) for r in records for c in r['z']))


if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
