import DeadRawScan
namespace DeadRecordScan
open DeadRawScan

def pack (bytes : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => getDigit bytes off + 64 * pack bytes (off+1) n

def checkRecord (a s : ByteArray) (k num i : Nat) : Bool :=
  let off := (29+k)*i
  let v := getFour a (off+5)
  let n := pack s (40*v) 20
  let p := pack s (40*v+20) 20
  let es := pack a (off+9+k) 20
  let ds := (List.range k).map (fun q => Fin.ofNat' 119 (getDigit a (off+9+q)))
  v<num && getDigit a (off+4)>0 && (es &&& n)==0 &&
    (ds.all fun d => !(n.testBit d.val)) && (ds.any fun d => p.testBit d.val)

def checkChunk (a s : ByteArray) (k num size : Nat) : Bool :=
  a.size == (29+k)*size && allUp (checkRecord a s k num) size
end DeadRecordScan
