"""Check all finite wave implications. Expects built grade, facet, frontier and action modules on LEAN_PATH."""
from argparse import ArgumentParser
import os
from pathlib import Path
import subprocess
from time import monotonic
from build_grades import compile_lean

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('build',type=Path)
    a=p.parse_args()
    src=Path(__file__).resolve().parent
    out=a.build.resolve();lib=out/'lib'
    lib.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(lib),os.environ.get('LEAN_PATH','')]))
    cfiles=[]
    for mod in ['GradeCore','FacetKernel','WaveNative']:
        c=out/(mod+'.c')
        compile_lean(mod,src,lib,env,['-c',str(c)])
        cfiles.append(str(c))
    plugin=out/'libWaveNative.so'
    subprocess.run(['leanc','-DLEAN_EXPORTING','-O3','-fPIC','-shared',*cfiles,'-o',str(plugin)],check=True,env=env)
    for mod in ['WaveData','WaveChecks','WaveLevels','CertifiedWaves']:
        start=monotonic()
        opts=['-Dinterpreter.prefer_native=true','--plugin='+str(plugin)] if mod=='WaveLevels' else []
        compile_lean(mod,src,lib,env,opts)
        print(f'{mod} verified in {monotonic()-start:.1f}s',flush=True)
if __name__=='__main__':main()
