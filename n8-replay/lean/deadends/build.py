"""Prepare, embed and compile all archived deadend witnesses as Lean theorems."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import time
from prepare_dead import prepare

def sources(out,m):
    (out/'DeadTable.lean').write_text('''import DeadSemantics
namespace N8Audit.DeadArchive
def signs : ByteArray := (include_str "sign.dat").toUTF8
def coords : ByteArray := (include_str "z.dat").toUTF8
theorem dimensions : signs.size = 688307*40 ∧ coords.size = 688307*40 := by native_decide
end N8Audit.DeadArchive
''')
    (out/'DeadTableChecked.lean').write_text('''import DeadTable
import DeadBatchSound
namespace N8Audit.DeadArchive
theorem all_vectors : every (vectorOK coords signs) 688307 = true :=
  batch_sound coords signs 688307 (by native_decide)
end N8Audit.DeadArchive
''')
    chunks=m['chunks']
    for c in chunks:
        mod=c['module']
        (out/(mod+'.lean')).write_text(f'''import DeadTable
import DeadRecordSound
namespace N8Audit.DeadArchive.{mod}
def bytes : ByteArray := (include_str "{mod}.dat").toUTF8
theorem checked : allGood bytes signs {c["size"]} 688307 {c["rows"]} = true := by
  rw [←checkChunk_eq]
  native_decide
end N8Audit.DeadArchive.{mod}
''')
    final='import DeadTableChecked\n'+''.join('import '+c['module']+'\n' for c in chunks)
    final+='''
namespace N8Audit.DeadArchive
/-- The original stage, original row index and original positive, one-based
SQLite wave are retained when the dead rows are collected into literal chunks. -/
def contains (k : Nat) (r : Entry) : Prop :=
  '''
    final+=' ∨\n  '.join(f'(k = {c["size"]} ∧ ∃ i : Fin {c["rows"]}, r = entry {c["module"]}.bytes {c["size"]} i.val)' for c in chunks)
    final+='''

theorem checked_at {k : Nat} {r : Entry} (h : contains k r) : good signs r 688307 = true := by
  rcases h with '''+' | '.join('h' for _ in chunks)+'\n'
    for c in chunks:
        final+=f'''  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp {c["module"]}.checked).2 i i.isLt
'''
    final+='''
/-- The actual separator at each of the 14,009,192 original dead parents
is dual feasible on its recorded union and positive on a parent label. -/
theorem every_record_separates {k : Nat} {r : Entry} (h : contains k r) :
    sepOn (parent r) (parent r ∪ extras r) :=
  let ok := checked_at h
  record_sound ok (every_sound all_vectors r.vectorId (good_id ok))

theorem count : '''+' + '.join(str(c['rows']) for c in chunks)+''' = 14009192 := by decide

#print axioms every_record_separates
end N8Audit.DeadArchive
'''
    (out/'CertifiedDeadends.lean').write_text(final)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['run','state','dictionary','build','mathlib_project','frontier_oleans']:
        parser.add_argument(name,type=Path)
    parser.add_argument('--workers',type=int,default=2)
    parser.add_argument('--relabelling-oleans',type=Path,help='compile transport under concrete marking permutations')
    args=parser.parse_args()
    dest=args.build.resolve()
    out=dest/'chunks'
    lib=dest/'lib'
    lib.mkdir(parents=True,exist_ok=True)
    here=Path(__file__).resolve().parent
    m=prepare(args.run.resolve(),args.state.resolve(),args.dictionary.resolve(),out)
    frozen=here/'dead-chunks.json'
    if frozen.exists() and json.loads(frozen.read_text())!=m:
        raise ValueError('The supplied original data differ from the frozen witness manifest')
    sources(out,m)
    project=args.mathlib_project.resolve()
    paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=project,text=True).strip().split(os.pathsep)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(lib),str(args.frontier_oleans.resolve())]+[str((project/p).resolve()) for p in paths if p])
    if args.relabelling_oleans:
        env['LEAN_PATH']=str(args.relabelling_oleans.resolve())+os.pathsep+env['LEAN_PATH']
    def compile(p,options=()):
        t=time.monotonic()
        cmd=['lean',*options,'--root='+str(p.parent),'-j1','-o',str(lib/(p.stem+'.olean')),str(p)]
        result=subprocess.run(cmd,cwd=p.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if result.returncode:
            raise RuntimeError(p.name+'\n'+result.stdout)
        print(f'{p.name}: proved in {time.monotonic()-t:.1f}s',flush=True)
        if result.stdout:print(result.stdout,end='',flush=True)
    print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True)
    compile(here/'DeadSemantics.lean')
    compile(here/'AnchorExample.lean')
    compile(out/'DeadTable.lean')
    for module in ['DeadRawScan','DeadRecordScan','DeadVectorScan','DeadVectorBatch']:
        compile(here/(module+'.lean'),['-c',str(dest/(module+'.c'))])
    for name, deps in [('DeadRecordScan',['DeadRawScan']),
                       ('DeadVectorBatch',['DeadVectorScan','DeadRecordScan','DeadRawScan'])]:
        compiled=[str(dest/(m+'.c')) for m in [name,*deps]]
        plugin=dest/('lib'+name+'.so')
        subprocess.run(['leanc','-O3','-DLEAN_EXPORTING','-fPIC','-shared',
                        *compiled,'-o',str(plugin)],check=True)
    for name in ['DeadRecordSound','DeadVectorSound','DeadBatchSound']:
        compile(here/(name+'.lean'))
    def fast(p):
        code='DeadVectorBatch' if p.stem=='DeadTableChecked' else 'DeadRecordScan'
        return compile(p,['-Dinterpreter.prefer_native=true','--plugin='+str(dest/('lib'+code+'.so'))])
    stages=[out/'DeadTableChecked.lean']+[out/(c['module']+'.lean') for c in m['chunks']]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for _ in pool.map(fast,stages): pass
    compile(out/'CertifiedDeadends.lean')
    if args.relabelling_oleans:
        compile(here/'DeadRelabel.lean')
        compile(here/'DeadArchiveOrbit.lean')

if __name__=='__main__':main()
