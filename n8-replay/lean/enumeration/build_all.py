"""Build the semantic checker, the literal archive chunks and the combined proof.

Use Lean 4.19.0 and Mathlib v4.19.0 (commit c44e0c8...). Run in a configured
Mathlib project, or give its root with --mathlib-project. To limit memory set
--workers 1. The build directory is disposable; all literals are regenerated.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess

from prepare_frontiers import full_theorem, prepare


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('run',type=Path)
    parser.add_argument('build',type=Path)
    parser.add_argument('--mathlib-project',type=Path,default=Path.cwd())
    parser.add_argument('--workers',type=int,default=1)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    build = args.build.resolve()
    oleans = build/'lib'
    modules = build/'chunks'
    oleans.mkdir(parents=True,exist_ok=True)
    project = args.mathlib_project.resolve()
    paths = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=project,text=True).strip().split(os.pathsep)
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(oleans)]+[str((project/p).resolve()) for p in paths if p])
    def compile(src):
        cmd = ['lean','--root='+str(src.parent),'-j1','-o',str(oleans/(src.stem+'.olean')),str(src)]
        p = subprocess.run(cmd,cwd=src.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode:
            raise RuntimeError(' '.join(cmd)+'\n'+p.stdout)
        return 'checked '+src.name+'\n'+p.stdout
    print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True)
    chunks = prepare(args.run.resolve(),modules)
    full_theorem(modules,chunks)
    for name in ('FrontierSemantics','ArchivedCells'):
        print(compile(here/(name+'.lean')),end='',flush=True)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for log in pool.map(compile,[modules/(c['module']+'.lean') for c in chunks]):
            print(log,end='',flush=True)
    print(compile(modules/'CertifiedFrontiers.lean'),end='',flush=True)
    for name in ('RealWaves','FrontierSeparators'):
        print(compile(here/(name+'.lean')),end='',flush=True)


if __name__=='__main__':
    main()
