"""Encode the hash-checked NumPy payloads and generate Lean proof modules.

Each byte of the payload is the original zero-based partition ID plus one.
This gives single-byte UTF-8 with no NUL. The proof modules use include_str
so that their propositions concern these literals. The split into parts
keeps the Lean compiler's peak memory bounded.
"""
from hashlib import sha256
from pathlib import Path
import json
import sys
import numpy as np

COUNTS = [3,14,93,835,9121,109660,1297444,13973757,109166,790,74,14,0]
CHUNK = 400000


def emit_chunk(out, k, first, idx, data):
    n = len(data)
    module = f'FrontierChunk{idx:03}'
    file = module+'.dat'
    payload = (data+1).tobytes()
    if bytes(v-1 for v in payload[:1024]) != data.tobytes()[:1024]:
        raise ValueError('Encoding mismatch')
    (out/file).write_bytes(payload)
    (out/(module+'.lean')).write_text(f'''import ArchivedCells
namespace N8Audit.{module}
def bytes : ByteArray := (include_str "{file}").toUTF8
theorem checked : stageOK bytes {n} {k} = true := by native_decide
end N8Audit.{module}
''')
    return dict(module=module, size=k, first=first, rows=n, source=file, payload_sha256=sha256(payload).hexdigest())


def prepare(run, out):
    out.mkdir(parents=True, exist_ok=True)
    manifest = []
    chunks = []
    for k,n in enumerate(COUNTS,1):
        name = f'size-{k:03}/frontier.npy'
        fp = run/name
        manifest.append(f'{sha256(fp.read_bytes()).hexdigest()}  {name}\n')
        a = np.load(fp, mmap_mode='r', allow_pickle=False)
        if a.shape != (n,k) or a.dtype!=np.uint8 or not a.flags.c_contiguous:
            raise ValueError(f'Invalid NumPy layout for {name}')
        for i in range(0,max(n,1),CHUNK):
            data = a[i:i+CHUNK]
            if (data>=119).any() or (data[:,1:]<=data[:,:-1]).any():
                raise ValueError(f'Invalid partition IDs in {name}')
            rec = emit_chunk(out,k,i,len(chunks),data)
            chunks.append(rec)
    if (sha256(''.join(manifest).encode()).hexdigest() !=
        '5878bf613e5614be1d5e505af14e22ad4965daba788a6e9481aa54f69ee08ff3'):
        raise ValueError('Frontier input hashes differ')
    (out/'chunks.json').write_text(json.dumps(chunks,indent=2)+'\n')
    return chunks


def full_theorem(out, chunks):
    imports = '\n'.join('import '+c['module'] for c in chunks)
    alternatives = []
    proofs = []
    for c in chunks:
        alt = (f'(∃ i : Fin {c["rows"]}, '
               f'C = asCell (row {c["module"]}.bytes {c["size"]} i))')
        alternatives.append(alt)
        proofs.append('  · obtain ⟨i,rfl⟩ := h\n'
                      f'    exact stage_sound {c["module"]}.checked _ i.isLt')
    n = len(chunks)
    rowproofs = []
    for c in chunks:
        m = c['module']
        rowproofs.append('  · obtain ⟨i,rfl⟩ := h\n'
            f'    exact ⟨row {m}.bytes {c["size"]} i.val, rfl,\n'
            f'      every_sound ((Bool.and_eq_true _ _).mp {m}.checked).2 i.val i.isLt⟩')
    constructors = ' | '.join('h' for _ in chunks)
    census = ' + '.join(str(c['rows']) for c in chunks)
    text = imports + '\nnamespace N8Audit\n\n'
    text += '/-- Membership of a labelled row among the 13 published canonical frontiers. -/\n'
    text += 'def inArchivedFrontier (C : Finset Label) : Prop :=\n  '
    text += ' ∨\n  '.join(alternatives) + '\n\n'
    text += '-- Empty size-thirteen contributes an empty Fin 0.\n'
    text += f'theorem archived_count : {census} = 15500971 := by decide\n\n'
    text += '''/-- Realizable designs are excluded even on proper subsets of every archived row.
The coefficient field is arbitrary, and in particular may be the real numbers. -/
theorem no_design_on_archived_frontiers {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {C : Finset Label} (h : inArchivedFrontier C) :
    ¬ supports C R := by
'''
    text += '  rcases h with '+constructors+'\n'+'\n'.join(proofs)+'\n'
    text += """
theorem archived_rows_checked {C : Finset Label} (h : inArchivedFrontier C) :
    ∃ ds : List Nat, C = asCell ds ∧ archiveCheck ds = true := by
"""
    text += '  rcases h with '+constructors+'\n'+'\n'.join(rowproofs)+'\n'
    text += '#print axioms no_design_on_archived_frontiers\nend N8Audit\n' 
    (out/'CertifiedFrontiers.lean').write_text(text)


if __name__=='__main__':
    run, out = map(Path,sys.argv[1:])
    chunks = prepare(run,out)
    full_theorem(out,chunks)
    print(f'{len(chunks)} embedded chunks; {sum(c["rows"] for c in chunks)} rows.')
