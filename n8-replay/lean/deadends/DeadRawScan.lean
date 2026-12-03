import Std

/-! Byte-level original/compact archive comparison, specialized to scan a row
without constructing lists or 119-bit integers. DeadRawSound proves its meaning. -/
namespace DeadRawScan

def allUp (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if f n then allUp f n else false

@[inline] def getDigit (data : ByteArray) (off : Nat) : Nat := data[off]!.toNat-1
@[inline] def getFour (data : ByteArray) (off : Nat) : Nat :=
  getDigit data off + 64*(getDigit data (off+1) + 64*(getDigit data (off+2) + 64*getDigit data (off+3)))

@[inline] def rowMatches (lookup records frontier deaths masks : ByteArray)
    (k source localI count lookupI : Nat) : Bool :=
  let wave := deaths[localI]!.toNat-33
  if wave==0 then true else
    let j := getFour lookup (4*lookupI)
    let off := (29+k)*j
    j < count && getFour records off == source && getDigit records (off+4) == wave &&
    allUp (fun g => (getDigit records (off+9+g))%119 == frontier[localI*k+g]!.toNat-1) k &&
    allUp (fun g => getDigit records (off+9+k+g) == (masks[20*localI+g]!.toNat-33)%64) 20

/-- Scan an original-input interval inside one fixed 400,000-row page and one
compact witness chunk. Visible parameters spell out every offset. -/
def scan (lookup records frontier deaths masks : ByteArray)
    (k source localI count lookupI size : Nat) : Bool :=
  allUp (fun t => rowMatches lookup records frontier deaths masks k (source+t) (localI+t) count (lookupI+t)) size
end DeadRawScan
