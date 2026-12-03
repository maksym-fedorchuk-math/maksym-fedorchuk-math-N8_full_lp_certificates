import PackedMask
import FrontierLookup
import SlotGrades

namespace N8Audit.DeadArchive
open Overnight.AtlasRows

def bound (k i : Nat) (r : Entry) : Bool :=
  r.sourceIndex == i && r.wave == deathAt k i && r.labels.map Fin.val == rowAt k i &&
    r.extras == packedFn (extraDigitAt k i) 20

theorem bound_sound {k i : Nat} {r : Entry} (h : bound k i r = true) :
    r.sourceIndex = i ∧ r.wave = deathAt k i ∧
    parent r = cellAt k i ∧ extras r = extraAt k i := by
  simp only [bound,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1.1,h.1.1.2,?_,?_⟩
  · ext d
    change d ∈ r.labels.toFinset ↔ d ∈ asCell (rowAt k i)
    rw [List.mem_toFinset,mem_asCell,← h.1.2,List.mem_map]
    constructor
    · intro hd; exact ⟨d,hd,rfl⟩
    · rintro ⟨e,he,eq⟩
      exact (Fin.ext eq : e=d) ▸ he
  · ext d
    simp only [extras,Finset.mem_filter,Finset.mem_univ,true_and,mem_extraAt,extraBitAt,h.2]
    rw [packedFn_bit]
    omega

/-- Each original source ordinal either has wave zero or supplies its own
range-checked pointer to a literal dead record. -/
def pointer (lookup : ByteArray) (j : Nat) : Nat := packed lookup (4*j) 4

def boundAt (lookup records : ByteArray) (k first count j : Nat) : Bool :=
  if deathAt k (first+j) == 0 then true else
    let x := pointer lookup j
    x < count && bound k (first+j) (entry records k x)

theorem source_bound {look records : ByteArray} {k lo count size i : Nat}
    (ok : every (boundAt look records k lo count) size = true)
    (low : lo ≤ i) (hi : i < lo+size) (death : 0 < deathAt k i) :
    ∃ j : Fin count, bound k i (entry records k j.val) = true := by
  have h := every_sound ok (i-lo) (by omega)
  rw [boundAt,show lo+(i-lo)=i by omega,if_neg (by simpa using (Nat.ne_of_gt death))] at h
  exact ⟨⟨pointer look (i-lo), by simpa using (Bool.and_eq_true _ _).mp h |>.1⟩,
    ((Bool.and_eq_true _ _).mp h).2⟩

end N8Audit.DeadArchive
