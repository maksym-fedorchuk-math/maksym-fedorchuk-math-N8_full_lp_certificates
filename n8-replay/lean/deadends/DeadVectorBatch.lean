import DeadVectorScan
import DeadRecordScan
namespace DeadVectorBatch
open DeadRawScan DeadRecordScan DeadVectorScan

def readZ (a : ByteArray) (i : Nat) (j : Fin 20) : Int :=
  (getDigit a (40*i+2*j.val)+64*getDigit a (40*i+2*j.val+1) : Nat) - (1024 : Int)

def lastWeight (a : ByteArray) (i : Nat) (p : Fin 21) : Int :=
  if hp : p.val<20 then readZ a i ⟨p.val,hp⟩ else
    -((List.finRange 20).map (readZ a i)).sum

def vector (a s : ByteArray) (rows : Array (List (Fin 21))) (i : Nat) : Bool :=
  vectorSigns rows (Array.ofFn (lastWeight a i)) (pack s (40*i) 20) (pack s (40*i+20) 20)

def batch (a s : ByteArray) (rows : Array (List (Fin 21))) (n : Nat) : Bool :=
  allUp (vector a s rows) n
end DeadVectorBatch
