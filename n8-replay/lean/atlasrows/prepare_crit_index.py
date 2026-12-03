from pathlib import Path
import json
import sys
import numpy as np
run, witnesses, target = map(Path, sys.argv[1:])
target.mkdir(parents=True,exist_ok=True)
by_cell = {}
for level in json.loads(witnesses.read_text())['stages']:
    for w in level:
        key = tuple(w['cell'])
        if key in by_cell:
            raise ValueError('Duplicate critical representative')
        by_cell[key] = len(by_cell)
seen=set()
for k in range(1,14):
    rows = np.load(run/f'size-{k:03}'/'critical.npy', allow_pickle=False)
    order = [by_cell[tuple(r)] for r in rows]
    seen.update(order)
    np.asarray(order, dtype='<u4').tofile(target/f'{k:03}.critical')
if seen!=set(range(3929)): raise ValueError('Critical index set')
