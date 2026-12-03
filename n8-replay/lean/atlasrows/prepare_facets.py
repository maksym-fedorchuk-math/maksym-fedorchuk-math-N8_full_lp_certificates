"""Encode deletion-chart lookup hints; each generated Lean stage checks the images."""
import argparse, hashlib, json, os, subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import numpy as np

COUNTS=[1,3,14,93,835,9121,109660,1297444,13973757,109166,790,74,14,0]
CHUNK=400000
def prepare(cache,out):
    lib=out/'lib'; lib.mkdir(parents=True,exist_ok=True); specs=[]
    for k,n in enumerate(COUNTS[1:],1):
        path=lambda ext: cache/f'{k:03}.{ext}'
        if path('idx').stat().st_size != n*k*4 or path('perm').stat().st_size != n*k*2:
            raise ValueError(('Invalid chart byte lengths',k))
        if n:
            indices=np.memmap(path('idx'),dtype='<u4',mode='r',shape=(n*k,))
            perms=np.memmap(path('perm'),dtype='<u2',mode='r',shape=(n*k,))
        for first in range(0,max(n,1),CHUNK):
            count=min(CHUNK,n-first);m=f'Facets{len(specs):03}'
            d=np.empty((count*k,7),dtype=np.uint8); sl=slice(first*k,(first+count)*k)
            if count:
                for h in range(4):d[:,h]=32+((indices[sl]>>(6*h))&63)
                for h in range(3):d[:,4+h]=32+((perms[sl]>>(6*h))&63)
                if indices[sl].max()>=2**24:raise ValueError('Unencodable face index')
            f=out/(m+'.dat');b=d.tobytes();f.write_bytes(b)
            (out/(m+'.lean')).write_text(f'import Init\nnamespace Overnight.AtlasRows.{m}\ndef bytes : ByteArray := (include_str "{m}.dat").toUTF8\nend Overnight.AtlasRows.{m}\n')
            specs.append(dict(m=m,k=k,first=first,n=count,sha256=hashlib.sha256(b).hexdigest()))
    (out/'facet-literals.json').write_text(json.dumps(specs,indent=1)+'\n')
    s='\n'.join('import '+i['m'] for i in specs)+'\nnamespace Overnight.AtlasRows\n'
    s+='def facetChunks : Nat → Array ByteArray\n'
    for k in range(1,14):
        vals=','.join(d['m']+'.bytes' for d in specs if d['k']==k)
        s+=f'  | {k} => #[{vals}]\n'
    s+='  | _ => #[]\nend Overnight.AtlasRows\n'
    (out/'FacetLookupData.lean').write_text(s)
    return specs

def compile_module(build,stem,lean):
    p=subprocess.run([lean,'-j1','--root='+str(build),'-o',str(build/'lib'/(stem+'.olean')),str(build/(stem+'.lean'))],cwd=build,capture_output=True,text=True)
    if p.returncode:raise ValueError((stem,p.stdout,p.stderr))
    return stem
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('cache',type=Path);p.add_argument('build',type=Path)
    p.add_argument('--lean',default='lean');p.add_argument('--jobs',type=int,default=2);a=p.parse_args()
    a.build=a.build.resolve();a.cache=a.cache.resolve()
    specs=prepare(a.cache,a.build)
    os.environ['LEAN_PATH']=str(a.build/'lib')+os.pathsep+os.environ.get('LEAN_PATH','')
    with ThreadPoolExecutor(max_workers=a.jobs) as t:
        for n in t.map(lambda rec:compile_module(a.build,rec['m'],a.lean),specs):
            print('Embedded '+n,flush=True)
    print('Compiled '+compile_module(a.build,'FacetLookupData',a.lean),flush=True)
