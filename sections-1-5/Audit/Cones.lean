import Audit.Consequences
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Audit

/-- Finite-ray form of the minimization argument in Proposition 6.6.
The score is a fixed separating functional on generators normalized by q=1.
For a critical candidate, subtracting a small P-vector leaves a Q-vector.
Its coefficients on the normalized generators have sum less than one. -/
theorem noncritical_generator {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rays : Finset ι) (score : ι → K) (critical : ι → Prop)
    (outside : ∃ i ∈ rays, score i < 0)
    (subtract : ∀ i ∈ rays, critical i → ∃ c : ι → K,
      (∀ j ∈ rays, 0 ≤ c j) ∧ (∑ j ∈ rays, c j) < 1 ∧
      (∑ j ∈ rays, c j*score j) ≤ score i) :
    ∃ i ∈ rays, score i < 0 ∧ ¬critical i := by
  obtain ⟨k,hk,sk⟩ := outside
  obtain ⟨i,hi,low⟩ := rays.exists_min_image score ⟨k,hk⟩
  have neg := lt_of_le_of_lt (low k hk) sk
  refine ⟨i,hi,neg,?_⟩
  intro h
  obtain ⟨c,hc,mass,val⟩ := subtract i hi h
  have lower : (∑ j ∈ rays, c j)*score i ≤ ∑ j ∈ rays, c j*score j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (low j hj) (hc j hj))
  have strict := mul_lt_mul_of_neg_right mass neg
  linarith

end Audit
