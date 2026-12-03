import FrontierLookup
import FacetLookupData
import FacetKernel
import OrbitHints

namespace Overnight.AtlasRows

def facetRow (k i j : Nat) :=
  FacetKernel.rowIndex (facetChunks k)[i/400000]! ((i%400000)*k+j)

def facetPerm (k i j : Nat) :=
  FacetKernel.permIndex (facetChunks k)[i/400000]! ((i%400000)*k+j)

def facetRowOK (k i : Nat) :=
  FacetKernel.checkRow OrbitHints.action (stageChunks k) (facetChunks k)
    (FacetKernel.maskArray (stageChunks (k-1)) (k-1) (counts (k-1))) k (counts (k-1)) i

/-- The checked lookup identifies a genuine marking permutation and the
preceding row. The equivalence is for every raw partition ID. -/
theorem lookup_sound {k i t : Nat} (checked : facetRowOK k i = true) (ht : t<k) :
    facetRow k i t < counts (k-1) ∧ facetPerm k i t < 40320 ∧ memberAt k i t < 119 ∧
    (∀ d ∈ rowAt k i, d < 119) ∧
    ∀ n, n ∈ rowAt (k-1) (facetRow k i t) ↔
      ∃ d ∈ rowAt k i, d ≠ memberAt k i t ∧
        OrbitHints.act OrbitHints.action (facetPerm k i t) d = n := by
  let ds := rowAt k i
  let q := facetRow k i t
  let p := facetPerm k i t
  let y := memberAt k i t
  change (ds.all (·<119) && FacetKernel.allRows _ k) = true at checked
  obtain ⟨hb,hslots⟩ := (Bool.and_eq_true _ _).mp checked
  have h := FacetKernel.allRows_ok hslots ht
  change ((decide (q < counts (k-1)) && decide (p<40320)) &&
    (FacetKernel.image OrbitHints.action p y ds ==
      (FacetKernel.maskArray (stageChunks (k-1)) (k-1) (counts (k-1)))[q]!)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have Hy : y ∈ ds := by
    change memberAt k i t ∈ rowAt k i
    rw [rowAt_eq_map]
    exact List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩
  have B : ∀ d ∈ ds, d<119 := by simpa only [List.all_eq_true,decide_eq_true_eq] using hb
  refine ⟨h.1.1,h.1.2,B y Hy,B,?_⟩
  have E := h.2.trans (FacetKernel.maskArray_at _ _ _ q h.1.1)
  intro n
  change n ∈ FacetKernel.rawRow (stageChunks (k-1)) (k-1) q ↔ _
  apply Iff.trans (FacetKernel.mask_spec _ n).symm
  rw [← E]
  change (FacetKernel.image OrbitHints.action p y ds).testBit n = true ↔ ∃ d ∈ ds, d ≠ y ∧ OrbitHints.act OrbitHints.action p d = n
  unfold OrbitHints.act
  exact FacetKernel.image_spec OrbitHints.action p y n ds
end Overnight.AtlasRows
