import PositiveTrace
import PrimalEffectivity

namespace Overnight.PositiveTrace
open N8Audit N8Geometry

/-- Rational stratal effectivity in the concrete boundary presentation, from the
one-sided labelled archive check. The vector s records the rational multiples of
the pair-balance relations converting d to the nonnegative representative b. -/
theorem rational_effectivity {Row : Nat → Type} (t : Data Row) (act : ActionsSound)
    (ok : Verified t ℚ) (d : Label → ℚ) (fnef : ∀ j, 0 ≤ ∑ i, d i*matrix ℚ i j) :
    ∃ (b : Label → ℚ) (s : Fin (Fintype.card Equation) → ℚ), (∀ i, 0 ≤ b i) ∧
      ∀ i, b i = d i + ∑ p, equation ℚ ((Fintype.equivFin Equation).symm p) i*s p := by
  classical
  apply Cone.boundary_representative_of_containment
    (fun p => equation ℚ ((Fintype.equivFin Equation).symm p)) (matrix ℚ) _ d fnef
  rintro a ⟨nn,hb⟩
  exact cone_containment t act ok a ⟨nn,fun h => by simpa using hb ((Fintype.equivFin Equation) h)⟩

#print axioms rational_effectivity
end Overnight.PositiveTrace
