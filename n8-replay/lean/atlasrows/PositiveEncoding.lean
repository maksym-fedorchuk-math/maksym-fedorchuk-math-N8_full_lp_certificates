import Std

namespace Overnight.PositiveSlots
/-- Each chunk covers consecutive parents at one size. Offsets are local to
that chunk. A record encodes 40320 * child ordinal + permutation ordinal. -/
structure Packed where
  offsets : ByteArray
  entries : ByteArray
  deriving Inhabited
@[inline] def dig (bytes : ByteArray) (p : Nat) := bytes[p]!.toNat - 33
@[inline] def read4 (b : ByteArray) (p : Nat) := dig b p + 93 *
  (dig b (p+1) + 93*(dig b (p+2) + 93*dig b (p+3)))
@[inline] def read6 (b : ByteArray) (p : Nat) := read4 b p +
  74805201*(dig b (p+4) + 93*dig b (p+5))
@[inline] def beginAt (p : Packed) (i : Nat) := read4 p.offsets (4*i)
@[inline] def recordAt (p : Packed) (pos : Nat) := read6 p.entries (6*pos)
def block : Nat → Nat
  | 7 => 16384
  | 8 => 400000
  | _ => 40000
end Overnight.PositiveSlots
