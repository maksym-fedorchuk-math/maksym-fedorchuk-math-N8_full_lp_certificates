#!/usr/bin/env python3
"""Build portable host binaries from bundled sources, without network access."""
import argparse,os,subprocess,tempfile,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def main():
    p=argparse.ArgumentParser();p.add_argument('--force',action='store_true');a=p.parse_args()
    code=ROOT/'code';dest=code/'native_cells.so'
    filters=code/'native_filters.so'
    if a.force or not filters.exists():
        subprocess.run([os.environ.get('ANTON_CXX','g++'),'-O3','-std=c++17','-fPIC','-shared',
                        str(code/'native_filters.cpp'),'-o',str(filters)+'.partial'],check=True)
        os.replace(str(filters)+'.partial',filters)
    if dest.exists() and not a.force:return
    with tempfile.TemporaryDirectory(prefix='nauty-build-',dir=ROOT) as tmp:
        tmp=Path(tmp);v=tmp/'nauty';shutil.copytree(code/'vendor/nauty2_8_8',v)
        cc=os.environ.get('ANTON_CC','gcc')
        with (tmp/'build.log').open('w') as log:
            try:
                subprocess.run(['sh','./configure',f'CC={cc}','CFLAGS=-O3 -fPIC'],cwd=v,stdout=log,stderr=subprocess.STDOUT,check=True)
                sources=[str(v/(n+'.c')) for n in ['nauty','nautil','naugraph','schreier','naurng']]
                subprocess.run([cc,'-O3','-fPIC','-shared','-Wl,-Bsymbolic','-I'+str(v),str(code/'native_cells.c'),*sources,'-lm','-o',str(tmp/'native_cells.so')],stdout=log,stderr=subprocess.STDOUT,check=True)
            except subprocess.CalledProcessError:
                print((tmp/'build.log').read_text());raise
        os.replace(tmp/'native_cells.so',dest)
    print('PASS: compiled bundled nauty 2.8.8 batch backend',flush=True)
if __name__=='__main__':main()
