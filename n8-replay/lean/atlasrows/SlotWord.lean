import Std
namespace Overnight.SlotBits
structure Mask where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, BEq, Repr, Inhabited
@[inline] def same (a b : Mask) : Bool := a.lo == b.lo && a.hi == b.hi
@[inline] def zero : Mask := ⟨0,0⟩
@[inline] def one (n : Nat) : Mask :=
  if n < 64 then ⟨1 <<< n.toUInt64,0⟩
  else if n < 119 then ⟨0,1 <<< (n-64).toUInt64⟩ else zero
@[inline] def join (a b : Mask) : Mask := ⟨a.lo ||| b.lo,a.hi ||| b.hi⟩
@[specialize] def collect (f : Nat → Nat) : Nat → Mask
  | 0 => zero
  | n+1 => join (one (f n)) (collect f n)

end Overnight.SlotBits
