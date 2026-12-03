import PositiveRawDb
import PositiveSlotCheck

namespace Overnight.PositiveSlots
open Overnight.AtlasRows N8Audit SlotBits

theorem fastEntry_eq (k i : Nat) (m : Mask) (d v : Nat) :
    Fast.checkEntry (view k) k i m d v = entryValid k i m d v := by
  have tag : Fast.rawTag (view k) k i d = slotTag k i d := rfl
  have death : Fast.rawDeath (view k) (k+1) (v/40320) = deathAt (k+1) (v/40320) := rfl
  have number : (view k).critical.size = criticalTable.size := by simp [view,critArray]
  have raw (r x : Nat) : Fast.rawAct OrbitHints.action r x = applyRaw r x := by
    simp only [Fast.rawAct,applyRaw,OrbitHints.act]
  have cr (j r : Nat) : Fast.maskCrit (view k).action r (view k).critical[j]! = movedCritical j r := by
    simp only [Fast.maskCrit,view,movedCritical,raw]
  have fr (j r : Nat) : Fast.maskMoved (view k).action (view k).children[j/400000]!
      r ((j%400000)*(k+1)) (k+1) = movedFrontier (k+1) j r := by
    simp only [Fast.maskMoved,view,movedFrontier,rowBytes,raw]
  have nc : (view k).nextCount = counts (k+1) := rfl
  simp only [Fast.checkEntry,entryValid,verifyEntry,tag,death,number,cr,fr,nc]

theorem fastWalk_eq (k i : Nat) (m : Mask) (p : Packed) (j : Nat) (ds : List Nat) :
    Fast.walk (view k) k i m p j ds = rowWalk k i m p j ds := by
  induction ds generalizing j with
  | nil => rfl
  | cons d ds ih =>
    simp only [Fast.walk,rowWalk,fastEntry_eq,ih]

theorem fastRow_eq (k i j : Nat) (p : Packed) :
    Fast.row (view k) k i j p = checkRow k i j p := by
  unfold Fast.row checkRow
  change (if hasSlots k i then _ else true) = (if hasSlots k i then _ else true)
  split
  · exact fastWalk_eq k i (sourceMask k i) p _ _
  · rfl

theorem fastSpan_eq (k b : Nat) (p : Packed) (n : Nat) :
    Fast.span (view k) k b p n = checkSpan k b p n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Fast.span,checkSpan,fastRow_eq,ih]
end Overnight.PositiveSlots
