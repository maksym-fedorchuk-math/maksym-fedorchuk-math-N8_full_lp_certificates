"""Compile the immutable grade/mask pages. Inherit the pinned Mathlib and frontier LEAN_PATH."""
from argparse import ArgumentParser
from pathlib import Path
import os
import shutil
import subprocess
from prepare_grades import make

def compile_lean(name,source,build,env,extra=()):
    path=source/(name+'.lean')
    subprocess.run(['lean','-j1','--root='+str(source),*extra,'-o',str(build/(name+'.olean')),str(path)],
                   env=env,check=True)

def main():
    p=ArgumentParser(description=__doc__)
    for arg in ('atlas_cache','wave_state','build'):
        p.add_argument(arg,type=Path)
    args=p.parse_args()
    here=Path(__file__).resolve().parent
    work=args.build.resolve()
    make(args.atlas_cache.resolve(),args.wave_state.resolve(),work)
    lib=work/'lib';lib.mkdir(exist_ok=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(lib),os.environ.get('LEAN_PATH','')]))
    for mod in ['GradeCore','SlotGrades']:
        shutil.copyfile(here/(mod+'.lean'),work/(mod+'.lean'))
    mods=['GradeCore']+[a.stem for a in sorted(work.glob('GradeChunk*.lean'))]+['GradeDB','SlotGrades']
    for mod in mods:
        compile_lean(mod,work,lib,env)
        print(mod,flush=True)
if __name__=='__main__':main()
