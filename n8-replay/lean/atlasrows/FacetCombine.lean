import FacetAddress
import FacetScanner
namespace Overnight.AtlasRows

theorem upToLast {P : Nat → Prop}
    (g01 : P 1)
    (g02 : P 2)
    (g03 : P 3)
    (g04 : P 4)
    (g05 : P 5)
    (g06 : P 6)
    (g07 : P 7)
    (g08 : P 8)
    (g09 : P 9)
    (g10 : P 10)
    (g11 : P 11)
    (g12 : P 12)
    {k i : Nat} (hk : 0<k) (hi : i<counts k) : P k := by
  have bound : k ≤ 12 := by
    by_contra! h
    have z : counts k = 0 := by unfold counts; split <;> omega
    omega
  interval_cases k
  · exact g01
  · exact g02
  · exact g03
  · exact g04
  · exact g05
  · exact g06
  · exact g07
  · exact g08
  · exact g09
  · exact g10
  · exact g11
  · exact g12

theorem fromStage {k i : Nat} (hi : i<counts k)
    (ok : FacetKernel.stage OrbitHints.action (stageChunks k) (stageChunks (k-1))
      (facetChunks k) k (counts (k-1)) (counts k) = true) : facetRowOK k i = true := by
  exact FacetKernel.allRows_ok ok hi
end Overnight.AtlasRows
