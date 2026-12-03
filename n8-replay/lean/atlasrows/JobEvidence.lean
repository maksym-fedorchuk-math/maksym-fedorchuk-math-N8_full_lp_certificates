import BindingLogic
import PositiveSemantics

/-! The literal job rows, pointer database, digit classifications and shape proofs
are fixed here. The upper-level numerical modules compute the three bounded tests
and bind each archived negative separator to the availability mask on the same row. -/
namespace Overnight.AtlasRows
open Overnight.N8Geometry Overnight.PositiveSlots

theorem evidence_of_checks
    (pointers : allValid = true)
    (facets : ∀ {k i : Nat}, 0 < k → i < counts k → facetRowOK k i = true)
    (waves : ∀ {k i : Nat}, 1 ≤ k → k ≤ 12 → i < counts k → rowWave k i = true)
    (separators : ∀ {k i : Nat}, k < 13 → i < counts k → 0 < deathAt k i →
      N8Audit.sepOn (cellAt k i) (cellAt k i ∪ extraAt k i)) :
    Binding.Evidence slotChild slotPerm where
  shape := ⟨fun h => row_sorted h,fun h mem => row_bounded h mem,fun h => card_cellAt h⟩
  facet := facets
  pointer := positive_sound_of_check pointers
  waves := waves
  separator := separators

#print axioms evidence_of_checks
end Overnight.AtlasRows
