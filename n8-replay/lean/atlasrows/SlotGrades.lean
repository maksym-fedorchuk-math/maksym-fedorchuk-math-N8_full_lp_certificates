import GradeDB
import FrontierSemantics
namespace Overnight.AtlasRows
open N8Audit
@[inline] def pageAt (k i : Nat) : GradePage := gradeDB[k]![i / 400000]!
@[inline] def hasSlots (k i : Nat) : Bool := denseRow (pageAt k i) (i%400000) != 0
@[inline] def slotTag (k i d : Nat) : Nat :=
  let page := pageAt k i
  let row := denseRow page (i%400000)
  if row==0 then 0 else gradeCode (digit page.grid (119*(row-1)+d))
@[inline] def deathAt (k i : Nat) : Nat := digit (pageAt k i).deaths (i%400000)
@[inline] def extraDigitAt (k i g : Nat) : Nat := digit (pageAt k i).extras (20*(i%400000)+g)
@[inline] def extraBitAt (k i d : Nat) : Bool := (extraDigitAt k i (d/6)).testBit (d%6)
def extraAt (k i : Nat) : Finset Label := Finset.univ.filter (fun d => extraBitAt k i d.val)
theorem mem_extraAt {k i : Nat} {d : Label} : d ∈ extraAt k i ↔ extraBitAt k i d.val = true := by
  simp [extraAt]
theorem noSlots {k i : Nat} (h : hasSlots k i = false) (d : Nat) : slotTag k i d = 0 := by
  simp [hasSlots] at h
  simp [slotTag,h]
def slotLabels (k i : Nat) : List Nat :=
  if hasSlots k i then (List.range 119).filter (fun d => 0 < slotTag k i d) else []
theorem slotTag_pos_mem {k i d : Nat} (hd : d<119) (hp : 0<slotTag k i d) : d ∈ slotLabels k i := by
  cases hh : hasSlots k i with
  | false => simp [noSlots hh] at hp
  | true => simp [slotLabels,hh,hd,hp]
end Overnight.AtlasRows
