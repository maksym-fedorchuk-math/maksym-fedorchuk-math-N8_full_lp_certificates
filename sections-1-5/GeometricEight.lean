import KeelTailConsequences
import N8Picard

/-! From the tested eight-point rational presentation to the geometric
version of the Strong F-conjecture. Each interface field concerns only a
change of coordinates, the known F-curve pairing, or the class of an
explicit nonnegative sum of boundary divisors. -/
namespace Audit.GeometricEight
open Audit.Bridge Audit.GKM Audit.TailCorollaries Audit.KeelTails
open Overnight.N8Geometry N8Audit

structure Presentation {g : Geometry} (h : TailGeometry g) where
  coordinates : g.Div 8 ≃ rationalPicardPresentation
  intersections (D : g.Div 8) : g.FNef D → ∀ j, 0 ≤ evalF (coordinates D) j
  boundary (b : Label → ℚ) : (∀ i, 0 ≤ b i) → h.effective (coordinates.symm (boundaryClass b))

def AlgebraicStrong : Prop := ∀ D : rationalPicardPresentation, (∀ j, 0 ≤ evalF D j) →
  ∃ b : Label → ℚ, (∀ i, 0 ≤ b i) ∧ D = boundaryClass b

theorem strong_at_eight {g : Geometry} (h : TailGeometry g) (E : Presentation h)
    (finite : AlgebraicStrong) : strongAt h 8 := by
  intro D fn
  obtain ⟨b,nn,eq⟩ := finite _ (E.intersections D fn)
  have hd : D = E.coordinates.symm (boundaryClass b) := E.coordinates.apply_eq_iff_eq_symm_apply.mp eq
  exact hd.symm ▸ E.boundary b nn

/-- All eight-point computation enters through the distinct, finite
presentation theorem. The stable genus-zero endpoint n=3 is a point. -/
theorem corollary_from_eight {g : Geometry} (h : TailGeometry g) (E : Presentation h)
    (finite : AlgebraicStrong)
    (form : ∀ {n} (D : g.Div n), 4 ≤ n → g.Symmetric D → g.FNef D → Nonempty (KeelFormula h D))
    (smaller : ∀ m, 4 ≤ m → m ≤ 7 → strongAt h m)
    (point : ∀ D : g.Div 3, g.Nef D)
    {p : ℕ} (fam : GKM.Families g p) (G : GKM.BridgeInputs fam) :
    (∀ n, 3 ≤ n → n ≤ 44 → symmetricAt g n) ∧
    (p ≠ 2 → ∀ gen, 2 ≤ gen → gen ≤ 44 → GKM.positiveAt fam gen 0) := by
  obtain ⟨z,pos⟩ := corollary_1_5_from_keel h form smaller (strong_at_eight h E finite) fam G
  refine ⟨?_,pos⟩
  intro n hn hn44
  rcases eq_or_lt_of_le hn with he|gt
  · subst n
    exact fun D _ _ => point D
  · exact z _ gt hn44

#print axioms strong_at_eight
#print axioms corollary_from_eight
end Audit.GeometricEight
