import WaveReduction
import CertifiedWaves

/-! Public theorems for job 3608536 and the archived endpoint check. -/
namespace Overnight.CertifiedEight
open N8Audit Overnight.N8Geometry Overnight.AtlasRows Overnight.PositiveSlots

theorem recorded : Binding.Evidence slotChild slotPerm :=
  recorded_of_waves valid_row

/-- Every eight-marking cell is critical or supports no nonzero effective design. -/
theorem cells (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (C : Finset Label) :
    Cone.critical (matrix R) C ∨ ¬supports C R := Binding.cells recorded R C

/-- Every nonnegative balanced curve vector is a nonnegative combination of actual
F-curve columns, including when the coefficient field is the real numbers. -/
theorem containment (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∀ a : Label → R, Cone.design (equation R) a → Cone.generated (matrix R) a := Binding.containment recorded R

/-- The strong F-conjecture in the rational Keel presentation for eight markings. -/
theorem strong_F (D : rationalPicardPresentation) (fnef : ∀ j, 0≤evalF D j) :
    ∃ b : Label → ℚ, (∀ i, 0≤b i) ∧ D=boundaryClass b := Binding.strong_F recorded D fnef

#print axioms cells
#print axioms containment
#print axioms strong_F
end Overnight.CertifiedEight
