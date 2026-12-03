"""Compile the positive slot data pages or their finite checked theorems."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from time import monotonic


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('build', type=Path)
    p.add_argument('mode', choices=['data','check'])
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--only', nargs='+', type=int)
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--resume', action='store_true')
    p.add_argument('--dynlib', action='append', default=[])
    a = p.parse_args()
    dest = a.build.resolve()
    source = dest/'data'
    lib = dest/'lib'
    lib.mkdir(exist_ok=True)
    cs=json.loads((source/'positive-pages.json').read_text())
    selected=a.only if a.only is not None else list(range(a.start,len(cs)))
    def compile(i):
        page=cs[i]['module']
        module=('Check' if a.mode=='check' else '')+page
        out=lib/(module+'.olean')
        if a.resume and out.is_file():
            return f'{module} already checked'
        cmd=['lean','-j1','--root='+str(source),*['--load-dynlib='+s for s in a.dynlib],'-o',str(out),str(source/(module+'.lean'))]
        t=monotonic()
        p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode:
            raise RuntimeError(f'{module} returned {p.returncode}: {p.stdout}')
        return f'{module} {cs[i]["records"]:,} positive slots in {monotonic()-t:.2f}s'
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        for line in pool.map(compile,selected):
            print(line,flush=True)
if __name__=='__main__':
    main()
