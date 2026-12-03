import Alternatives

/-! Numerical identities and the normalized improvement in the paper's proof. -/
namespace Overnight.Cone
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- q on an unordered partition of sizes a,b (a+b=n). -/
def partitionCoefficient (a b : K) : K := a*b/(a+b-1)-1

theorem coefficient_positive {a b : K} (ha : 1<a) (hb : 1<b) :
    0 < partitionCoefficient a b := by
  have hd : 0 < a+b-1 := by linarith
  have id : a*b-(a+b-1)=(a-1)*(b-1) := by ring
  have p := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  unfold partitionCoefficient
  apply sub_pos.mpr; apply (lt_div_iff₀ hd).2
  linarith

set_option linter.unusedSectionVars false in
theorem singleton_coefficient {b : K} (hb : 0 < b) : partitionCoefficient 1 b=0 := by
  unfold partitionCoefficient
  rw [show 1+b-1=b by ring,one_mul,div_self hb.ne',sub_self]

set_option linter.unusedSectionVars false in
/-- Add the three pair unions and subtract the four branches. Singleton branch
coefficients vanish, so this also gives the usual intersection when branches are singletons. -/
theorem four_branches_normalized (a b c d : K) :
    partitionCoefficient (a+b) (c+d) + partitionCoefficient (a+c) (b+d) +
    partitionCoefficient (a+d) (b+c) - partitionCoefficient a (b+c+d) -
    partitionCoefficient b (a+c+d) - partitionCoefficient c (a+b+d) -
    partitionCoefficient d (a+b+c) = 1 := by
  let n := a+b+c+d-1
  unfold partitionCoefficient
  rw [show a+b+(c+d)-1=n by dsimp [n]; ring,show a+c+(b+d)-1=n by dsimp [n]; ring,
    show a+d+(b+c)-1=n by dsimp [n]; ring,show a+(b+c+d)-1=n by dsimp [n]; ring,
    show b+(a+c+d)-1=n by dsimp [n]; ring,show c+(a+b+d)-1=n by dsimp [n]; ring,
    show d+(a+b+c)-1=n by dsimp [n]; ring]
  simp only [div_eq_mul_inv]
  ring

/-- Once a separator and its minimizer on the q=1 slice have been chosen, the paper's
strict objective improvement follows from exactly these four inequalities. -/
theorem normalized_descent (value witness step qv : K)
    (negative : value < 0) (nonnegative : 0 ≤ witness)
    (positive_step : 0 < step) (positive_witness : 0 < qv) (small : step*qv<1) :
    (value-step*witness)/(1-step*qv)<value := by
  apply (div_lt_iff₀ (sub_pos.mpr small)).2
  rw [mul_sub,mul_one]
  linarith [mul_nonneg positive_step.le nonnegative,mul_neg_of_neg_of_pos negative
    (mul_pos positive_step positive_witness)]

/-- Strict F-positivity in the manuscript and the closed inequalities used in the
linear program give the same notion, including an empty family of columns. -/
theorem complementary_iff_strict {n m : ℕ} (A : Fin n → Fin m → K)
    (J : Finset (Fin n)) :
    complementary A J ↔ ∃ d : Fin n → K, positiveOrthant d ∧
      (∀ i ∈ J, d i=0) ∧ ∀ j, 0 < ∑ i, d i * A i j := by
  classical
  constructor
  · rintro ⟨d,hn,hz,h⟩
    exact ⟨d,hn,hz,fun j => lt_of_lt_of_le zero_lt_one (h j)⟩
  · rintro ⟨d,hn,hz,h⟩
    by_cases he : (Finset.univ : Finset (Fin m)).Nonempty
    · obtain ⟨j,_,best⟩ := Finset.univ.exists_min_image (fun j => ∑ i, d i*A i j) he
      set s := ∑ i, d i*A i j with hs
      have p : 0 < s := h j
      refine ⟨fun i => s⁻¹*d i,fun i => mul_nonneg (inv_pos.mpr p).le (hn i),
        fun i hi => by simp [hz i hi],fun k => ?_⟩
      simp_rw [mul_assoc,←Finset.mul_sum]
      calc
        1 = s⁻¹*s := (inv_mul_cancel₀ p.ne').symm
        _ ≤ s⁻¹*∑ i, d i*A i k :=
          mul_le_mul_of_nonneg_left (best k (Finset.mem_univ k)) (inv_pos.mpr p).le
    · exact ⟨d,hn,hz,fun k => False.elim (he ⟨k,Finset.mem_univ k⟩)⟩

#print axioms four_branches_normalized
#print axioms normalized_descent
#print axioms complementary_iff_strict
end Overnight.Cone
