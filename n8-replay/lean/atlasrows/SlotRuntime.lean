import SlotWord
import PositiveEncoding
import GradeCore

/-! CPU implementation of the pure witness checker. All inputs are ordinary
Lean values. This module alone can be compiled as a small shared library. -/
namespace Overnight.PositiveSlots.Fast
open Overnight.SlotBits Overnight.AtlasRows

structure View where
  parents : Array ByteArray
  children : Array ByteArray
  grades : Array (Array GradePage)
  critical : Array (Array Nat)
  action : ByteArray
  nextCount : Nat

@[inline] def rawAct (a : ByteArray) (r d : Nat) : Nat :=
  if d<119 then a[r*119+d]!.toNat else 119
@[inline] def maskRow (bs : ByteArray) (base n : Nat) : Mask :=
  collect (fun j => bs[base+j]!.toNat-1) n
@[inline] def maskMoved (action bs : ByteArray) (r base n : Nat) : Mask :=
  collect (fun j => rawAct action r (bs[base+j]!.toNat-1)) n
@[inline] def maskCrit (action : ByteArray) (r : Nat) (xs : Array Nat) : Mask :=
  collect (fun j => rawAct action r xs[j]!) xs.size
@[inline] def maskParent (v : View) (k i : Nat) :=
  maskRow (v.parents[i/400000]!) ((i%400000)*k) k
@[inline] def gradePage (v : View) (k i : Nat) := (v.grades[k]!)[i/400000]!
@[inline] def rawTag (v : View) (k i d : Nat) :=
  let page := gradePage v k i
  let nr := denseRow page (i%400000)
  if nr == 0 then 0 else gradeCode (digit page.grid (119*(nr-1)+d))
@[inline] def rawDeath (v : View) (k i : Nat) := digit (gradePage v k i).deaths (i%400000)
@[inline] def nonemptyRow (v : View) (k i : Nat) := denseRow (gradePage v k i) (i%400000) != 0

def checkEntry (v : View) (k i : Nat) (m : Mask) (d val : Nat) : Bool :=
  let child := val/40320
  let r := val%40320
  let tag := rawTag v k i d
  r<40320 &&
    if tag == 254 then
      child<v.critical.size && same (join (one d) m) (maskCrit v.action r v.critical[child]!)
    else
      child<v.nextCount &&
        tag == (if (if tag==254 then 0 else rawDeath v (k+1) child) == 0 then 255
          else if tag==254 then 0 else rawDeath v (k+1) child) &&
        same (join (one d) m) (maskMoved v.action (v.children[child/400000]!)
           r ((child%400000)*(k+1)) (k+1))

def walk (v : View) (k i : Nat) (m : Mask) (p : Packed) : Nat → List Nat → Bool
  | _, [] => true
  | j, d::ds => checkEntry v k i m d (recordAt p j) && walk v k i m p (j+1) ds

def row (v : View) (k i off : Nat) (p : Packed) : Bool :=
  if nonemptyRow v k i then walk v k i (maskParent v k i) p (beginAt p off)
    (if nonemptyRow v k i then (List.range 119).filter (fun d => 0 < rawTag v k i d) else [])
  else true

def span (v : View) (k start : Nat) (p : Packed) : Nat → Bool
  | 0 => true
  | n+1 => row v k (start+n) n p && span v k start p n

end Overnight.PositiveSlots.Fast
