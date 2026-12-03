"""Build one native-decide theorem per literal deletion-chart chunk."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse,json,os,subprocess,time
from prepare_facets import COUNTS

def generate(build):
    specs=json.loads((build/'facet-literals.json').read_text())
    mods=[]
    for idx,x in enumerate(specs):
        k=x['k'];src=x['m'];m=f'FacetChecked{idx:03}'
        pairs=[(j,r) for j,r in enumerate(specs) if r['k']==k-1]
        previous=[f'FrontierChunk{j:03}' for j,_ in pairs]
        cur=f'FrontierChunk{idx:03}'
        inputs='\n'.join('import '+s for s in ['FacetKernel','OrbitHints',src,cur]+previous)
        arr=('#['+','.join('N8Audit.'+f+'.bytes' for f in previous)+']') if previous else '#[ByteArray.empty]'
        (build/(m+'.lean')).write_text(f'''{inputs}
namespace Overnight.AtlasRows.{m}
theorem checked : FacetKernel.block OrbitHints.action N8Audit.{cur}.bytes {src}.bytes
    {arr} {k} {COUNTS[k-1]} {x['n']} = true := by native_decide
end Overnight.AtlasRows.{m}
''');mods.append(m)
    return mods
if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('build',type=Path);p.add_argument('--lean',default='lean')
    p.add_argument('--plugin',action='append',default=[]);p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--only',nargs='*',type=int);a=p.parse_args();b=a.build.resolve();ls=generate(b)
    if a.only is not None:ls=[ls[i] for i in a.only]
    def work(m):
        cmd=[a.lean,'-j1','-Dinterpreter.prefer_native=true','--root='+str(b),*['--plugin='+s for s in a.plugin],'-o',str(b/'lib'/(m+'.olean')),str(b/(m+'.lean'))]
        t=time.monotonic()
        out=subprocess.run(cmd,capture_output=True,text=True)
        if out.returncode:raise RuntimeError((m,out.returncode,out.stdout,out.stderr))
        return f'{m} passed in {time.monotonic()-t:.1f}s'
    with ThreadPoolExecutor(max_workers=a.jobs) as executor:
        for message in executor.map(work,ls):print(message,flush=True)
