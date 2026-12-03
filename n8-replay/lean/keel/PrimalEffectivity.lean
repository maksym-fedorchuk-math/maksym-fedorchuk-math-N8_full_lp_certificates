import Alternatives
import N8Conclusion

/-! The primal form of the design-containment result. A boundary coefficient
vector d representing an F-nef divisor differs from a coordinatewise
nonnegative coefficient vector by a linear combination of the Keel relations.
Working over ℚ directly gives rational equivalence and rational coefficients
once the geometric boundary presentation is identified with that of the paper. -/

namespace Overnight.Cone

variable {K I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I]
variable {h m : ℕ}

/-- Solve d + Lᵀs ≥ 0 for the unrestricted relation multipliers s. -/
private def representativeRows (L : Fin h → I → K) (d : I → K) (i : I) :
    Polyhedron.Row K h := ⟨-d i, 0, fun p => -L p i⟩

/-- Polarity in boundary coordinates. The annihilator of L represents curve
classes. If every nonnegative balanced curve is a nonnegative combination of
the columns of A, every F-nef boundary divisor has a nonnegative
representative modulo the rows of L, over the same ordered field. -/
theorem boundary_representative_of_containment (L : Fin h → I → K) (A : I → Fin m → K)
    (cover : ∀ x, design L x → generated A x) (d : I → K)
    (fnef : ∀ j, 0 ≤ ∑ i, d i*A i j) :
    ∃ (b : I → K) (s : Fin h → K), positiveOrthant b ∧
      ∀ i, b i = d i + ∑ p, L p i*s p := by
  classical
  by_contra absent
  have impossible : ¬Polyhedron.imp (representativeRows L d) 0 := by
    rintro ⟨s,hs⟩
    apply absent
    refine ⟨fun i => d i + ∑ p, L p i*s p,s,fun i => ?_,fun _ => rfl⟩
    have hi := hs i
    simp only [representativeRows,Polyhedron.Row.eval,mul_zero,add_zero,neg_mul,
      Finset.sum_neg_distrib] at hi
    change 0 ≤ d i + ∑ p, L p i * s p
    linarith only [hi]
  obtain ⟨w,hw,hneg,hcols⟩ := (Polyhedron.farkas_coordinates _).1 impossible
  have hbalance : balanced L w := by
    intro j
    have hj := hcols j
    simpa [representativeRows,dot,mul_neg,Finset.sum_neg_distrib,mul_comm] using hj
  obtain ⟨z,hn,he⟩ := cover w ⟨hw,hbalance⟩
  have hnon : 0 ≤ dot d w := by
    rw [←he,dot_combination]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (fnef j) (hn j)
  have hstrict : 0 < -dot d w := by
    simpa [representativeRows,dot,mul_neg,Finset.sum_neg_distrib,mul_comm] using hneg
  linarith

end Overnight.Cone

namespace Overnight.N8Geometry
open N8Audit

/-- The rational eight-marking primal theorem, with precisely the two finite
trace interfaces in eight_marking_inclusion. A row indexed by (t,p) is
the difference between the p and reference-pair balance sums at t. -/
theorem eight_marking_rational_effectivity
    (run : N8Audit.Run (Cone.generated (matrix ℚ)))
    (reps : ∀ C : Finset Label, 0 < C.card → C.card < 13 →
      run.level C.card C → represented ℚ C)
    (d : Label → ℚ) (fnef : ∀ j, 0 ≤ ∑ i, d i*matrix ℚ i j) :
    ∃ (b : Label → ℚ) (s : Fin (Fintype.card Equation) → ℚ), (∀ i, 0 ≤ b i) ∧
      ∀ i, b i = d i + ∑ p, equation ℚ ((Fintype.equivFin Equation).symm p) i*s p := by
  classical
  apply Cone.boundary_representative_of_containment
    (fun p => equation ℚ ((Fintype.equivFin Equation).symm p)) (matrix ℚ) _ d fnef
  rintro a ⟨hn,hb⟩
  have bal : Cone.balanced (equation ℚ) a := by
    intro h
    simpa using hb ((Fintype.equivFin Equation) h)
  obtain ⟨w,hw,he⟩ := eight_marking_inclusion ℚ run reps a ((balance_iff ℚ a).1 bal) hn
  exact ⟨w,hw,funext he⟩

#print axioms Overnight.Cone.boundary_representative_of_containment
#print axioms eight_marking_rational_effectivity
end Overnight.N8Geometry
