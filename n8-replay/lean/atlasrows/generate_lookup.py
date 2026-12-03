"""Generate the shared indexing API from enumeration/chunks.json."""
from pathlib import Path
from itertools import groupby
import json

here = Path(__file__).resolve().parent
manifest=json.loads((here.parent/'enumeration'/'chunks.json').read_text())
groups={k:list(g) for k,g in groupby(manifest,lambda r:r['size'])}
for k,group in groups.items():
    assert all(c['first']==j*400000 for j,c in enumerate(group))
    assert all(c['rows']==400000 for c in group[:-1])
out=['''import CertifiedFrontiers
import FrontierShapeLib
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Chain
/-! The row ordering and the literal bytes are exactly those of the certified
frontier chunks. Each payload code is one plus the zero-based partition ID. -/
namespace Overnight.AtlasRows
open N8Audit

def counts : Nat → Nat
  | 0 => 1''']
for k,cs in groups.items(): out.append(f'  | {k} => {sum(c["rows"] for c in cs)}')
out.extend(['  | _ => 0','','def stageChunks : Nat → Array ByteArray','  | 0 => #[ByteArray.empty]'])
for k,cs in groups.items(): out.append(f'  | {k} => #['+', '.join(c['module']+'.bytes' for c in cs)+']')
out.extend(['  | _ => #[]','''
def rowBytes (k i : Nat) := (stageChunks k)[i / 400000]!
@[inline] def memberAt (k i j : Nat) := (rowBytes k i)[(i % 400000)*k+j]!.toNat - 1

@[simp] theorem memberAt_eq (k i j : Nat) : memberAt k i j =
    (rowBytes k i)[(i % 400000)*k+j]!.toNat - 1 := rfl

def rowAt (k i : Nat) := N8Audit.row (rowBytes k i) k (i % 400000)
def cellAt (k i : Nat) := asCell (rowAt k i)

theorem rowAt_eq_map (k i : Nat) : rowAt k i = (List.range k).map (memberAt k i) := rfl

@[simp] theorem rowAt_length (k i : Nat) : (rowAt k i).length = k := by simp [rowAt_eq_map]

theorem mem_cellAt_iff {d : Label} (k i : Nat) :
    d ∈ cellAt k i ↔ ∃ j < k, memberAt k i j = d.val := by
  simp only [cellAt,mem_asCell,rowAt_eq_map,List.mem_map,List.mem_range]

@[simp] theorem seed : cellAt 0 0 = ∅ := by ext d; simp [mem_cellAt_iff]

/-- Byte-for-byte binding of the global indexing scheme to a local stage
index and the bound used in its archived no-design proof. -/
theorem archived_at {k i : Nat} (hk : 0 < k) (hi : i < counts k) :
    inArchivedFrontier (cellAt k i) := by
  have hk' : k ≤ 12 := by
    by_contra! hh
    rcases k with _|k <;> try omega
    have hz : counts (k+1) = 0 := by
      unfold counts
      split <;> omega
    omega
  interval_cases k <;> simp only [counts] at hi'''])
for k,cs in groups.items():
    if k>12: continue
    out.append(f'  · have qbound : i / 400000 ≤ {len(cs)-1} := by omega')
    out.append('    interval_cases q : i / 400000')
    for j,c in enumerate(cs):
        idx=manifest.index(c)
        n=c['rows']
        h='Or.inl ' if idx<len(manifest)-1 else ''
        out.append('    · have mem : ∃ t : Fin '+str(n)+', cellAt '+str(k)+' i = asCell (row '+c['module']+'.bytes '+str(k)+' t) := by')
        out.append('        refine ⟨⟨i % 400000, by omega⟩, ?_⟩')
        out.append('        simp only [cellAt,rowAt,rowBytes,q]')
        out.append('        rfl')
        out.append('      exact '+'Or.inr ('*idx+h+'mem'+')'*idx)
out.append('''
theorem no_support_at {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {k i : Nat} (hk : 0 < k) (hi : i < counts k) : ¬supports (cellAt k i) R :=
  no_design_on_archived_frontiers (archived_at hk hi)

end Overnight.AtlasRows''')
out[-1]=out[-1].replace('end Overnight.AtlasRows',(here/'lookup_shape.inc').read_text()+'\nend Overnight.AtlasRows')
(here/'FrontierLookup.lean').write_text('\n'.join(out)+'\n')

# The converse verifies that the level-index API also reaches every original
# archived row without adding a second copy of any partition bytes.
inverse=['''import FrontierLookup
namespace Overnight.AtlasRows
open N8Audit

theorem indexed_iff_archived (C : Finset Label) :
    (∃ k i, 0 < k ∧ i < counts k ∧ cellAt k i = C) ↔ inArchivedFrontier C := by
  constructor
  · rintro ⟨k,i,hk,hi,rfl⟩
    exact archived_at hk hi
  · intro h
    rcases h with '''+' | '.join('h' for _ in manifest)]
for r in manifest:
    k,n,first=r['size'],r['rows'],r['first']
    inverse.extend(['    · obtain ⟨i,rfl⟩ := h', '      have hi := i.isLt'])
    if n==0:
        inverse.append('      omega')
        continue
    idx = f'({first}+i.val)'
    inverse.extend([f'      refine ⟨{k},{idx},by decide,?_,?_⟩',
        f'      · change {idx} < {sum(x["rows"] for x in groups[k])}',
        '        omega',
        f'      · have q : {idx}/400000 = {first//400000} := by omega',
        f'        have m : {idx}%400000 = i.val := by omega',
        '        simp only [cellAt,rowAt,rowBytes,q,m]', '        rfl'])
inverse.append('#print axioms indexed_iff_archived\nend Overnight.AtlasRows')
(here/'FrontierCoverage.lean').write_text('\n'.join(inverse)+'\n')
