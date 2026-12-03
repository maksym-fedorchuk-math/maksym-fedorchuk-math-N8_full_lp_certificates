import FrontierLookup
import CriticalArchive
import OrbitHints
import SlotBits

namespace Overnight.PositiveSlots
open N8Audit Overnight.AtlasRows SlotBits

def criticalTable : Array CriticalArchive.Witness := CriticalArchive.witnesses.toArray
def critArray : Array (Array Nat) := criticalTable.map fun w => w.cell.toArray

@[inline] def applyRaw (r x : Nat) : Nat :=
  if x < 119 then OrbitHints.act OrbitHints.action r x else 119

def sourceMask (k i : Nat) : Mask :=
  let bs := rowBytes k i
  let base := (i % 400000)*k
  collect (fun j => bs[base+j]!.toNat-1) k

def movedFrontier (k i r : Nat) : Mask :=
  let bs := rowBytes k i
  let base := (i % 400000)*k
  collect (fun j => applyRaw r (bs[base+j]!.toNat-1)) k

def movedCritical (i r : Nat) : Mask :=
  let xs := critArray[i]!
  collect (fun j => applyRaw r xs[j]!) xs.size

def sourceCritical (i : Nat) := asCell criticalTable[i]!.cell

def Hits (r : Nat) (C D : Finset Label) := ∀ x : Label,
    x ∈ D ↔ ∃ a ∈ C, OrbitHints.act OrbitHints.action r a.val = x.val

private theorem has_move (get : Nat → Nat) (n r : Nat) (C : Finset Label)
    (spec : ∀ x : Label, x ∈ C ↔ ∃ z < n, get z = x.val) (x : Label) :
    has (collect (fun j => applyRaw r (get j)) n) x = true ↔
       ∃ a ∈ C, OrbitHints.act OrbitHints.action r a.val = x.val := by
  rw [has_collect]
  constructor
  · rintro ⟨j,hj,eq⟩
    by_cases h : get j < 119
    · exact ⟨⟨get j,h⟩,(spec _).2 ⟨j,hj,rfl⟩,by simpa [applyRaw,h] using eq⟩
    · simp [applyRaw,h] at eq
      have := x.isLt
      omega
  · rintro ⟨a,hm,he⟩
    obtain ⟨j,hj,eq⟩ := (spec a).1 hm
    exact ⟨j,hj,by simpa [eq,applyRaw,a.isLt] using he⟩

theorem frontierMask (k i : Nat) (x : Label) :
    has (sourceMask k i) x = true ↔ x ∈ cellAt k i := by
  rw [mem_cellAt_iff]
  exact has_collect _ _ _

theorem has_movedFrontier (k i r : Nat) (x : Label) :
    has (movedFrontier k i r) x = true ↔ ∃ a ∈ cellAt k i,
      OrbitHints.act OrbitHints.action r a.val = x.val :=
  has_move (memberAt k i) k r (cellAt k i) (fun _ => mem_cellAt_iff k i) x

private theorem criticalRow {i : Nat} (hi : i < criticalTable.size) (x : Label) :
    x ∈ sourceCritical i ↔ ∃ j < (critArray[i]!).size, (critArray[i]!)[j]! = x.val := by
  have arr : critArray[i]! = criticalTable[i]!.cell.toArray := by
    simp [critArray,getElem!_pos,hi]
  rw [arr]
  simp only [sourceCritical,mem_asCell, List.size_toArray]
  constructor
  · intro h
    obtain ⟨j,hj,hv⟩ := List.getElem_of_mem h
    exact ⟨j,hj,by simpa [getElem!_pos, hj] using hv⟩
  · rintro ⟨j,hj,hv⟩
    have eq : criticalTable[i]!.cell[j] = x.val := by simpa [getElem!_pos,hj] using hv
    exact eq ▸ List.getElem_mem (l := criticalTable[i]!.cell) hj

theorem has_movedCritical (i r : Nat) (hi : i < criticalTable.size) (x : Label) :
    has (movedCritical i r) x = true ↔ ∃ a ∈ sourceCritical i,
      OrbitHints.act OrbitHints.action r a.val = x.val :=
  has_move _ _ r _ (criticalRow hi) x

theorem mask_implies_hits {k i : Nat} {d : Label} {r : Nat} {C : Finset Label} {m : Mask}
    (source : ∀ x : Label, has m x = true ↔ ∃ a ∈ C, OrbitHints.act OrbitHints.action r a.val = x.val)
    (h : same (join (one d.val) (sourceMask k i)) m = true) :
    Hits r C (insert d (cellAt k i)) := by
  intro x
  rw [←source x,←same_eq h,has_join,has_one,Bool.or_eq_true,decide_eq_true_eq,frontierMask]
  simp [Fin.ext_iff,eq_comm]

def verifyEntry (target : Mask) (k d tag child perm death : Nat) : Bool :=
  perm < 40320 &&
    if tag == 254 then
      child < criticalTable.size && same (join (one d) target) (movedCritical child perm)
    else
      child < counts (k+1) && tag == (if death == 0 then 255 else death) &&
        same (join (one d) target) (movedFrontier (k+1) child perm)

/-- The word "grade" and the two meanings of the child index are checked
together with every one of the 119 marked partition labels in the extension. -/
theorem verifyEntry_sound {k i tag child perm death : Nat} {d : Label}
    (h : verifyEntry (sourceMask k i) k d.val tag child perm death = true) :
    perm < 40320 ∧
      (if tag = 254 then child < criticalTable.size ∧ Hits perm (sourceCritical child) (insert d (cellAt k i))
       else child < counts (k+1) ∧ tag = (if death = 0 then 255 else death) ∧
           Hits perm (cellAt (k+1) child) (insert d (cellAt k i))) := by
  by_cases ht : tag = 254
  · simp [verifyEntry,ht] at h ⊢
    exact ⟨h.1,h.2.1,mask_implies_hits (has_movedCritical _ _ h.2.1) h.2.2⟩
  · simp [verifyEntry,ht] at h ⊢
    exact ⟨h.1,h.2.1.1,h.2.1.2,mask_implies_hits (has_movedFrontier _ _ _) h.2.2⟩

end Overnight.PositiveSlots
