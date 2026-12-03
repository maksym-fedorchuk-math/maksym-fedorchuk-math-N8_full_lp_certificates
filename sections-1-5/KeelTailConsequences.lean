import Audit.TailCorollaries
import BoundaryCuts
import Mathlib.Data.Fintype.EquivFin

namespace Audit.KeelTails
open Audit.TailCorollaries
variable {I : Type} [Fintype I]

theorem bag_card (v : I → ℕ) : (bag v).card = Fintype.card I := by simp [bag]

theorem bag_sum (v : I → ℕ) : (bag v).sum = ∑ i, v i := by
  change Multiset.sumAddMonoidHom (∑ i, ({v i}:Multiset ℕ)) = _
  simp [map_sum,Multiset.coe_sumAddMonoidHom]

theorem mass_zero {n : ℕ} (v : I → ℕ) (he : (bag v).sum = n) :
    (∑ i, (v i : ZMod n)) = 0 := by
  rw [← Nat.cast_sum,← bag_sum,he,ZMod.natCast_self]

noncomputable def chosenOrder (I : Type) [Fintype I] [de : DecidableEq I] : LinearOrder I :=
  let o := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  { o with
    toDecidableEq := de
    compare_eq_compareOfLessAndEq := by
      intro i j
      rw [← (Subsingleton.elim o.toDecidableEq de)]
      exact o.compare_eq_compareOfLessAndEq i j }

open KeelBalance.EffectiveBoundary
open Audit.Bridge Audit.GKM Audit.GraphTails Audit.Ascent

/-- Geometric data for one symmetric divisor. The last field identifies its
attaching pullback with the signed boundary coefficient vector in the actual
rational Keel presentation, with the chosen excluded mark selecting each
proper partition exactly once. No graph weighting is assumed. -/
structure KeelFormula {g : Geometry} (h : TailGeometry g) {n : ℕ} (D : g.Div n) where
  f : ZMod n → ℚ
  zero : f 0 = 0
  even : ∀ x, f (-x) = f x
  fnef : GroupFNef f
  quotient {I : Type} [Fintype I] [LinearOrder I] (root : I) (v : I → ℕ)
    (pos : ∀ i, 0 < v i) (total : (bag v).sum = n) (stable : 3 ≤ (bag v).card) :
    h.effective (h.attach D (bag v)) ↔
    effectiveBoundary (rootedSide root)
      (cutCoefficients (rootedSide root) (fun C => f (∑ i ∈ C, (v i : ZMod n))))

/-- Lemma 5.4 in the Keel quotient discharges the graph criterion of the
geometric tail formula. -/
noncomputable def graphFormula {g : Geometry} (h : TailGeometry g) {n : ℕ} (D : g.Div n)
    (F : KeelFormula h D) : TailFormula h D where
  f := F.f
  zero := F.zero
  even := F.even
  fnef := F.fnef
  graph := by
    intro I fi de v pos total stable
    letI : LinearOrder I := chosenOrder I
    have nz : 0 < Fintype.card I := by rw [bag_card] at stable; omega
    let root : I := Classical.choice (Fintype.card_pos_iff.mp nz)
    rw [F.quotient root v pos total stable,
      rooted_effective_iff_graph_mass root F.f F.zero F.even _ (mass_zero v total)]
    constructor
    · rintro ⟨w,hw,hb,hs⟩
      refine ⟨w,hw,hb,?_⟩
      intro C hc
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
      simpa [mass,graphCut,cross] using (hs i).symm
    · rintro ⟨w,hw,hb,hs⟩
      exact ⟨w,hw,hb,fun i => by simpa [mass,graphCut,cross] using (hs {i} (by simp)).symm⟩

/-- The triangular bound for arbitrary k, using the rooted Keel presentation. -/
theorem theorem_1_4_from_keel {g : Geometry} (h : TailGeometry g)
    (form : ∀ {n} (D : g.Div n), 4 ≤ n → g.Symmetric D → g.FNef D → Nonempty (KeelFormula h D))
    (k : ℕ) (small : ∀ m, 4 ≤ m → m ≤ k → strongAt h m)
    (n : ℕ) (hn : 4 ≤ n) (bound : n ≤ (k+1)*(k+2)/2-1) : symmetricAt g n :=
  strong_to_symmetric h (fun D hD sy fn => (form D hD sy fn).map (graphFormula h D))
    k small n hn bound

/-- The geometric input is now the cyclic attaching coefficient in the Keel
presentation. Graph ascent and its connection to that presentation are proved. -/
theorem corollary_1_5_from_keel {g : Geometry} (h : TailGeometry g)
    (form : ∀ {n} (D : g.Div n), 4 ≤ n → g.Symmetric D → g.FNef D → Nonempty (KeelFormula h D))
    (smaller : ∀ m, 4 ≤ m → m ≤ 7 → strongAt h m) (eight : strongAt h 8)
    {p : ℕ} (fam : GKM.Families g p) (G : GKM.BridgeInputs fam) :
    (∀ n, 4 ≤ n → n ≤ 44 → symmetricAt g n) ∧
    (p ≠ 2 → ∀ gen, 2 ≤ gen → gen ≤ 44 → GKM.positiveAt fam gen 0) := by
  apply corollary_1_5 h _ smaller eight fam G
  intro n D hn sy fn
  exact (form D hn sy fn).map (graphFormula h D)

#print axioms theorem_1_4_from_keel
#print axioms graphFormula
#print axioms corollary_1_5_from_keel
end Audit.KeelTails
