"""Replay all atlas and wave stages sequentially in a fresh cache."""
from pathlib import Path
import argparse
import subprocess
from time import monotonic

p=argparse.ArgumentParser(description=__doc__)
for arg in ('run','waves','cache','binary'):p.add_argument(arg,type=Path)
p.add_argument('mode',choices=['atlas','prune'])
p.add_argument('--stages',nargs='+',type=int)
a=p.parse_args()
ks=a.stages if a.stages else (range(1,14) if a.mode=='atlas' else range(13))
for k in ks:
    t=monotonic()
    subprocess.run([a.binary,a.mode,a.run,a.waves,a.cache,str(k)],check=True)
    print(f'wall {monotonic()-t:.2f} seconds',flush=True)
