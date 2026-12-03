"""Bind each nonzero archived death wave to its original parent and mask in Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
import numpy as np
from prepare_dead import digits

def prepare(state, archive, out):
    out.mkdir(parents=True,exist_ok=True)
    chunks=json.loads((archive/'dead-chunks.json').read_text())['chunks']
    bindings=[]
    for k in range(13):
        groups=[c for c in chunks if c['size']==k]
        waves=np.load(state/f'wave-{k:03}.npy',allow_pickle=False)
        live=np.flatnonzero(waves).astype(np.uint32)
        if not groups:
            if len(live):raise ValueError('Dead row at empty stage')
            continue
        for pos,c in enumerate(groups):
            fst=c['first']
            count=c['rows']
            lo=0 if pos==0 else int(live[fst])
            hi=len(waves) if pos+1==len(groups) else int(live[fst+count])
            name=c['module'].replace('DeadChunk','BindingChunk')
            idx=np.zeros(hi-lo,dtype=np.uint32)
            idx[live[fst:fst+count]-lo]=np.arange(count,dtype=np.uint32)
            buf=digits(idx,4).tobytes()
            (out/(name+'.dat')).write_bytes(buf)
            parts=[]
            start=lo
            while start<hi:
                stop=min(hi,400000*(start//400000+1))
                parts.append((start,stop))
                start=stop
            text=f"""import DeadRawSound
import {c['module']}
namespace N8Audit.DeadArchive.{name}
open Overnight.AtlasRows DeadRawScan
def lookup : ByteArray := (include_str "{name}.dat").toUTF8
"""
            for j,(start,stop) in enumerate(parts):
                text+=f"""private theorem part{j} : scan lookup {c['module']}.bytes (rowBytes {k} {start})
    (pageAt {k} {start}).deaths (pageAt {k} {start}).extras
    {k} {start} ({start}%400000) {count} ({start}-{lo}) {stop-start} = true := by native_decide
"""
            text+=f"""theorem checked : every (boundAt lookup {c['module']}.bytes {k} {lo} {count}) {hi-lo} = true := by
  apply every_of_forall
  intro t ht
"""
            for j,(start,stop) in enumerate(parts):
                if j+1<len(parts):
                    text+=f"""  by_cases q{j} : {lo}+t < {stop}
  · exact scan_part (by decide) (by decide) (by omega) (by omega) part{j}
"""
                else:
                    text+=f"""  exact scan_part (by decide) (by decide) (by omega) (by omega) part{j}
"""
            text+=f'end N8Audit.DeadArchive.{name}\n'
            (out/(name+'.lean')).write_text(text)
            bindings.append(dict(module=name,dead=c['module'],size=k,lo=lo,hi=hi,count=count,sha256=hashlib.sha256(buf).hexdigest()))
    zeroes='''import DeadBinding
namespace N8Audit.DeadArchive
open Overnight.AtlasRows
'''
    for k in range(6):
        zeroes+=f'theorem zero_{k} : every (fun i => deathAt {k} i == 0) (counts {k}) = true := by native_decide\n'
    zeroes+='end N8Audit.DeadArchive\n'
    (out/'EmptyDeathStages.lean').write_text(zeroes)
    (out/'bindings.json').write_text(json.dumps(bindings,indent=2)+'\n')
    text='import CertifiedDeadends\nimport EmptyDeathStages\n'+''.join('import '+b['module']+'\n' for b in bindings)
    text+='\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\nnamespace Overnight.AtlasRows\nopen N8Audit N8Audit.DeadArchive\n'
    for idx,b in enumerate(bindings):
        name,c,k,n,lo,hi=(b[x] for x in ('module','dead','size','count','lo','hi'))
        disj='  exact '+('Or.inr ('*idx)+('Or.inl hit' if idx!=len(bindings)-1 else 'hit')+(')'*idx)+'\n'
        text+=f'''private theorem linked_{idx} {{i : Nat}} (hlo : {lo}≤i) (hhi : i<{hi}) (hd : 0<deathAt {k} i) :
    ∃ r, contains {k} r ∧ bound {k} i r = true := by
  obtain ⟨j,hj⟩ := source_bound {name}.checked hlo hhi hd
  refine ⟨entry {c}.bytes {k} j.val,?_,hj⟩
  have hit : {k} = {k} ∧ ∃ t : Fin {n}, entry {c}.bytes {k} j.val = entry {c}.bytes {k} t.val :=
    ⟨rfl,j,rfl⟩
'''+disj
    text+='''
theorem original_dead_record {k i : Nat} (hk : k<13) (hi : i<counts k) (hd : 0<deathAt k i) :
    ∃ r, contains k r ∧ r.sourceIndex=i ∧ r.wave=deathAt k i ∧ parent r=cellAt k i ∧ extras r=extraAt k i := by
  suffices h : ∃ r, contains k r ∧ bound k i r = true by
    obtain ⟨r,hr,hb⟩ := h
    exact ⟨r,hr,bound_sound hb⟩
  interval_cases k
'''
    for k in range(13):
        group=[(idx,b) for idx,b in enumerate(bindings) if b['size']==k]
        if not group:
            text+=f'''  · have q := (beq_iff_eq.mp (every_sound zero_{k} i hi))
    omega
'''
            continue
        text+='  · simp only [counts] at hi\n'
        for n,(idx,b) in enumerate(group):
            if n<len(group)-1:
                text+=f'''    by_cases cutoff_{n} : i < {b['hi']}
    · exact linked_{idx} (by omega) cutoff_{n} hd
'''
            else:text+=f'''    exact linked_{idx} (by omega) hi hd
'''
    text+='''
/-- Every positive original death-time entry has its archived integer separator
on precisely its original recorded parent and mask. -/
theorem separatorAt {k i : Nat} (hk : k<13) (hi : i<counts k) (hd : 0<deathAt k i) :
    sepOn (cellAt k i) (cellAt k i ∪ extraAt k i) := by
  obtain ⟨r,hr,_,_,hc,he⟩ := original_dead_record hk hi hd
  rw [← hc,← he]
  exact every_record_separates hr

#print axioms original_dead_record
#print axioms separatorAt
end Overnight.AtlasRows
'''
    (out/'DeadAtlasRows.lean').write_text(text)
    return bindings

def main():
    p=argparse.ArgumentParser()
    for name in ['state','deadbuild','mathlib','frontier_oleans','raw_oleans','atlas_oleans']:
        p.add_argument(name,type=Path)
    p.add_argument('--workers',type=int,default=2)
    a=p.parse_args()
    d=a.deadbuild.resolve()
    lib=d/'lib'
    out=d/'binding'
    here=Path(__file__).resolve().parent
    bindings=prepare(a.state.resolve(),d/'chunks',out)
    manifest=here/'bindings.json'
    if manifest.exists() and json.loads(manifest.read_text())!=bindings:
        raise ValueError('Original-row pointer files differ from the frozen manifest')
    paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=a.mathlib,text=True).strip().split(os.pathsep)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(lib),str(a.raw_oleans.resolve()),str(a.atlas_oleans.resolve()),str(a.frontier_oleans.resolve())]+[str((a.mathlib/p).resolve()) for p in paths if p])
    def compile(src,options=()):
        start=time.monotonic()
        r=subprocess.run(['lean',*options,'--root='+str(src.parent),'-j1','-o',str(lib/(src.stem+'.olean')),str(src)],env=env,cwd=src.parent,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if r.returncode:raise RuntimeError(f'{src.name}\n{r.stdout}')
        print(f'{src.name}: proved in {time.monotonic()-start:.1f}s',flush=True)
        if r.stdout:print(r.stdout,end='',flush=True)
    compile(here/'PackedMask.lean')
    compile(here/'DeadBinding.lean')
    cc=d/'DeadRawScan.c'
    plugin=d/'libDeadRawScan.so'
    compile(here/'DeadRawScan.lean',['-c',str(cc)])
    subprocess.run(['leanc','-O3','-DLEAN_EXPORTING','-fPIC','-shared',str(cc),'-o',str(plugin)],check=True)
    compile(here/'DeadRawSound.lean')
    def fast(src): return compile(src,['-Dinterpreter.prefer_native=true','--plugin='+str(plugin)])
    compile(out/'EmptyDeathStages.lean')
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        for _ in pool.map(fast,[out/(c['module']+'.lean') for c in bindings]):pass
    compile(out/'DeadAtlasRows.lean')
    compile(here/'DeadConsequences.lean')

if __name__=='__main__': main()
