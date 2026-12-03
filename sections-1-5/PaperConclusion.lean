import CertifiedEight
import GeometricEight

/-! Corollary 1.5 using the job-specific eight-point proof. Arity eight is
supplied by CertifiedEight.strong_F on the actual archive matrices. -/
namespace Audit.PaperConclusion
open Bridge GKM TailCorollaries KeelTails GeometricEight

theorem strong_eight_geometric {g : Geometry} (h : TailGeometry g) (E : Presentation h) :
    strongAt h 8 :=
  strong_at_eight h E Overnight.CertifiedEight.strong_F

theorem corollary_1_5 {g : Geometry} (h : TailGeometry g) (E : Presentation h)
    (form : ∀ {n} (D : g.Div n), 4 ≤ n → g.Symmetric D → g.FNef D → Nonempty (KeelFormula h D))
    (smaller : ∀ m, 4 ≤ m → m ≤ 7 → strongAt h m)
    (point : ∀ D : g.Div 3, g.Nef D)
    {p : ℕ} (fam : GKM.Families g p) (G : GKM.BridgeInputs fam) :
    (∀ n, 3 ≤ n → n ≤ 44 → symmetricAt g n) ∧
    (p ≠ 2 → ∀ gen, 2 ≤ gen → gen ≤ 44 → GKM.positiveAt fam gen 0) :=
  corollary_from_eight h E Overnight.CertifiedEight.strong_F form smaller point fam G

#print axioms strong_eight_geometric
#print axioms corollary_1_5
end Audit.PaperConclusion
