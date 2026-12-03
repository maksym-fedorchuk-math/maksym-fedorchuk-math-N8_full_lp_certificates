"""Generate untrusted hints; supply RUN, temporary directory, and compiled exporter."""
import sys
from pathlib import Path
import subprocess
import numpy as np
run,cache,exe=map(Path,sys.argv[1:])
cache.mkdir(exist_ok=True,parents=True)
rows=[]
for k in range(1,14):
    parent=run/('initial' if k==1 else f'size-{k-1:03}')
    child=run/f'size-{k:03}'
    arrays=[np.load(p,mmap_mode='r',allow_pickle=False) for p in
            [parent/'frontier.npy',child/'frontier.npy',child/'critical.npy']]
    rows.append(' '.join(str(len(a)) for a in arrays))
    # Sparse atlas scratch file read as bytes by Lean, which checks every byte is zero.
    with (cache/f'{k:03}.blank').open('wb') as f:
        f.truncate(len(arrays[0])*119)
(cache/'counts').write_text('\n'.join(rows)+'\n')
subprocess.run([exe.resolve(),run,cache,cache/'counts','2'],check=True)
