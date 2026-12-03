import Std
namespace Overnight.AtlasRows
structure GradePage where
  compact : Bool
  directory : ByteArray
  grid : ByteArray
  deaths : ByteArray
  extras : ByteArray
  deriving Inhabited

@[inline] def digit (b : ByteArray) (p : Nat) : Nat := (b[p]!).toNat - 33
@[inline] def index4 (b : ByteArray) (p : Nat) : Nat :=
  digit b p + 64*(digit b (p+1) + 64*(digit b (p+2) + 64*digit b (p+3)))
@[inline] def denseRow (page : GradePage) (i : Nat) : Nat :=
  if page.compact then index4 page.directory (4*i) else i+1
@[inline] def gradeCode (c : Nat) : Nat :=
  if c==60 then 254 else if c==61 then 255 else c
end Overnight.AtlasRows
