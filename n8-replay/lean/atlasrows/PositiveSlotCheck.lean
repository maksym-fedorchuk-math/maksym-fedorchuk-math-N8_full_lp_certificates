import SlotGrades
import PositiveEncoding
import PositiveSlotCore

namespace Overnight.PositiveSlots
open N8Audit Overnight.AtlasRows SlotBits

def entryValid (k i : Nat) (m : Mask) (d v : Nat) : Bool :=
  let child := v/40320
  let tag := slotTag k i d
  let w := if tag == 254 then 0 else deathAt (k+1) child
  verifyEntry m k d tag child (v%40320) w

/-- A single sequential scan visits the proposed records in order of the
positive raw grades. The resulting pointwise theorem uses the first index of
the queried partition in that same list. -/
def rowWalk (k i : Nat) (m : Mask) (p : Packed) : Nat → List Nat → Bool
  | _, [] => true
  | j, d::ds => entryValid k i m d (recordAt p j) && rowWalk k i m p (j+1) ds

def checkRow (k i row : Nat) (p : Packed) : Bool :=
  if hasSlots k i then rowWalk k i (sourceMask k i) p (beginAt p row) (slotLabels k i) else true

def checkSpan (k start : Nat) (p : Packed) : Nat → Bool
  | 0 => true
  | n+1 => checkRow k (start+n) n p && checkSpan k start p n

theorem checkSpan_at {k start n : Nat} {p : Packed} (h : checkSpan k start p n = true)
    {i : Nat} (hi : i<n) : checkRow k (start+i) i p = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkSpan,Bool.and_eq_true] at h
    obtain ⟨now,prev⟩ := h
    by_cases he : i=n
    · simpa [he] using now
    · exact ih prev (by omega)

theorem rowWalk_at {k i : Nat} {m : Mask} {p : Packed} (ds : List Nat) (start d : Nat)
    (hd : d ∈ ds) (hv : rowWalk k i m p start ds = true) :
    entryValid k i m d (recordAt p (start+ds.idxOf d)) = true := by
  induction ds generalizing start with
  | nil => simp at hd
  | cons e ds ih =>
    simp only [rowWalk,Bool.and_eq_true] at hv
    obtain ⟨head,tail⟩ := hv
    by_cases h : e = d
    · subst e; simpa using head
    · have rest : d ∈ ds := (List.mem_cons.mp hd).resolve_left (Ne.symm h)
      simpa [List.idxOf_cons_ne,Ne.symm h,h,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih (start+1) rest tail

def packedSlot (p : Packed) (k i row d : Nat) :=
  recordAt p (beginAt p row+(slotLabels k i).idxOf d)

theorem checkRow_at {k i row : Nat} {p : Packed} (h : checkRow k i row p = true)
    (d : Label) (pos : 0 < slotTag k i d.val) :
    entryValid k i (sourceMask k i) d.val (packedSlot p k i row d.val) = true := by
  cases hs : hasSlots k i with
  | false => simp [noSlots hs] at pos
  | true =>
    exact rowWalk_at _ _ _ (slotTag_pos_mem d.isLt pos) (by simpa [checkRow,hs] using h)

end Overnight.PositiveSlots
