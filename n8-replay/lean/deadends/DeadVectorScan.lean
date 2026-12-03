import DeadRawScan
namespace DeadVectorScan
/-- This coefficient sum is evaluated on the root-7 pairs actually present
in one boundary partition. -/
def sparseScore (v : Array Int) (ps : List (Fin 21)) : Int :=
  ps.foldr (fun p acc => v[p.val]! + acc) 0

def vectorSigns (pairRows : Array (List (Fin 21))) (v : Array Int) (neg pos : Nat) : Bool :=
  DeadRawScan.allUp (fun d =>
    let s := sparseScore v pairRows[d]!
    neg.testBit d == (s < 0) && pos.testBit d == (0<s)) 119
end DeadVectorScan
