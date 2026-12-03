import FacetAllGrades
import FacetGeometric
import FacetCombine

namespace Overnight.AtlasRows
open N8Audit N8Audit.PartitionRelabel

/-- All 122,570,755 saved deletion charts bind a literal parent index and
marking permutation to the preceding level in its original file order. -/
theorem facet_row_OK {k i : Nat} (hk : 0<k) (hi : i<counts k) : facetRowOK k i = true := by
  exact fromStage hi (upToLast (P := fun s => facetStage s = true)
    grade01 grade02 grade03 grade04 grade05 grade06 grade07 grade08 grade09 grade10 grade11 grade12 hk hi)

theorem facet_checked {k i t : Nat} (hk : 0<k) (hi : i<counts k) (ht : t<k) :
    facetRow k i t < counts (k-1) ∧ facetPerm k i t < 40320 ∧ memberAt k i t < 119 ∧
    (∀ d ∈ rowAt k i, d < 119) ∧
    ∀ n, n ∈ rowAt (k-1) (facetRow k i t) ↔
      ∃ d ∈ rowAt k i, d ≠ memberAt k i t ∧
        OrbitHints.act OrbitHints.action (facetPerm k i t) d = n := lookup_sound (facet_row_OK hk hi) ht

theorem facet_binding {k i t : Nat} {j : Label} (hk : 0<k) (hi : i<counts k)
    (ht : t<k) (pos : j.val=memberAt k i t) :
    cellAt (k-1) (facetRow k i t) = atlasCell (chartAction k i t) ((cellAt k i).erase j) :=
  chart_maps_of_check (facet_row_OK hk hi) ht pos

#print axioms facet_row_OK
#print axioms facet_binding
end Overnight.AtlasRows
