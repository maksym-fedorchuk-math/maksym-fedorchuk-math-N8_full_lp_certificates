import Counterexample

/-! Nonzero designs of inclusion-minimal support generate extremal rays.
We use the standard cone definition: whenever u+v=b in the cone, each summand
is a nonnegative scalar multiple of b. This file finishes the existential
counterexample-ray statement without assuming an extreme-ray catalogue. -/
namespace Overnight.Cone
variable {K I H : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype I] {m : ℕ}

def realizes (L : H → I → K) (S : Finset I) : Prop :=
  ∃ b : I → K, design L b ∧ b ≠ 0 ∧ support b = S

def minimalSupport (L : H → I → K) (b : I → K) : Prop :=
  ∀ T, T ⊂ support b → ¬ realizes L T

omit [IsStrictOrderedRing K] in
theorem minimal_subdesign (L : H → I → K) {a : I → K} (ha : design L a) (hn : a ≠ 0) :
    ∃ b : I → K, design L b ∧ b ≠ 0 ∧ support b ⊆ support a ∧ minimalSupport L b := by
  classical
  let choices := (support a).powerset.filter (realizes L)
  have hn' : choices.Nonempty := ⟨support a,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun _ h => h),a,ha,hn,rfl⟩⟩
  obtain ⟨S,hS,least⟩ := choices.exists_min_image Finset.card hn'
  obtain ⟨hSa,b,hb,bn,hs⟩ := Finset.mem_filter.mp hS
  have sub := Finset.mem_powerset.mp hSa
  refine ⟨b,hb,bn,hs ▸ sub,?_⟩
  intro T hT realT
  rw [hs] at hT
  have hmem : T ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hT.1.trans sub),realT⟩
  exact (not_lt_of_ge (least T hmem)) (Finset.card_lt_card hT)

def multiple (u b : I → K) : Prop := ∃ t : K, 0 ≤ t ∧ ∀ i, u i=t*b i

/-- Every nonnegative balanced vector with smaller or equal support is collinear with
a minimal-support vector. The proof takes the first coefficient to vanish during
subtraction. -/
theorem multiple_of_support (L : H → I → K) {b u : I → K}
    (hb : design L b) (hu : design L u) (hs : support u ⊆ support b)
    (least : minimalSupport L b) : multiple u b := by
  classical
  by_cases zero : u = 0
  · subst u; exact ⟨0,le_rfl,fun i => by simp⟩
  have someU : (support u).Nonempty := by
    by_contra! he
    apply zero
    funext i
    have hm : i ∉ support u := fun hi => he ⟨i,hi⟩
    exact le_antisymm (le_of_not_gt (fun hi => hm (mem_support.mpr hi))) (hu.1 i)
  obtain ⟨k,hk,best⟩ := (support u).exists_min_image (fun i => b i/u i) someU
  have uk : 0 < u k := mem_support.mp hk
  have bk : 0 < b k := mem_support.mp (hs hk)
  let e := b k/u k
  have ep : 0 < e := div_pos bk uk
  let w := fun i => b i-e*u i
  have hw : design L w := by
    constructor
    · intro i; apply sub_nonneg.mpr
      by_cases hp : 0 < u i
      · exact (le_div_iff₀ hp).mp (best i (mem_support.mpr hp))
      · have hzero := le_antisymm (le_of_not_gt hp) (hu.1 i)
        simpa [hzero] using hb.1 i
    · intro j; simpa [w,hb.2 j,hu.2 j] using dot_sub_smul (L j) b u e
  have sub : support w ⊆ support b := by
    intro i hi
    apply mem_support.mpr
    have hi' : 0 < b i-e*u i := (mem_support (x := w) (i := i)).mp hi
    linarith [mul_nonneg ep.le (hu.1 i)]
  have wk : w k=0 := by
    change b k-(b k/u k)*u k=0
    rw [div_mul_cancel₀ _ uk.ne']; simp
  have strict : support w ⊂ support b := by
    refine ⟨sub,fun h => ?_⟩
    have hh := mem_support.mp (h (mem_support.mpr bk))
    simp [wk] at hh
  have wz : w = 0 := by
    exact Classical.byContradiction (fun hne => least _ strict ⟨w,hw,hne,rfl⟩)
  refine ⟨e⁻¹,(inv_pos.mpr ep).le,fun i => ?_⟩
  have hi : b i-e*u i=0 := congrFun wz i
  rw [sub_eq_zero.mp hi,←mul_assoc,inv_mul_cancel₀ ep.ne',one_mul]

/-- A ray generator in the usual additive definition for a cone. -/
def extremalGenerator (L : H → I → K) (b : I → K) : Prop :=
  design L b ∧ b ≠ 0 ∧ ∀ u v : I → K, design L u → design L v →
    (∀ i, u i+v i=b i) → multiple u b ∧ multiple v b

theorem minimal_is_extreme (L : H → I → K) (b : I → K) (hb : design L b)
    (nz : b ≠ 0) (min : minimalSupport L b) : extremalGenerator L b := by
  refine ⟨hb,nz,fun u v hu hv h => ?_⟩
  constructor
  · apply multiple_of_support L hb hu _ min
    intro i hi; apply mem_support.mpr
    linarith [mem_support.mp hi,h i,hv.1 i]
  · apply multiple_of_support L hb hv _ min
    intro i hi; apply mem_support.mpr
    linarith [mem_support.mp hi,h i,hu.1 i]

/-- Counterexample-ray proposition over any ordered field. The generation data and the
boundary balance equations are literal matrices. The hypotheses are q ≥ 0 in boundary
coordinates, q(F)=1, and the fact that F-curves satisfy the balance equations. -/
theorem counterexample_extremal_ray (A : I → Fin m → K) (L : H → I → K) (c : I → K)
    (cnonneg : positiveOrthant c) (normalize : ∀ j, (∑ i, c i*A i j) = 1)
    (columns : ∀ h j, (∑ i, L h i*A i j) = 0)
    (outside : ∃ x : I → K, design L x ∧ ¬ generated A x) :
    ∃ b : I → K, extremalGenerator L b ∧ ¬ generated A b ∧ ¬ critical A (support b) := by
  obtain ⟨x,hx,hxout⟩ := outside
  obtain ⟨a,ha,nz,nc⟩ := noncritical_residual A L c cnonneg normalize columns x hx hxout
  obtain ⟨b,hb,bn,sub,least⟩ := minimal_subdesign L ha nz
  have nc' : ¬ critical A (support b) := fun h => nc (critical_mono A sub h)
  refine ⟨b,minimal_is_extreme L b hb bn least,?_,nc'⟩
  rintro ⟨w,hw,hs⟩
  apply nc'; refine ⟨w,hw,hs ▸ bn,fun i hi => ?_⟩
  rw [hs]; exact le_of_not_gt (fun h => hi (mem_support.mpr h))

#print axioms multiple_of_support
#print axioms counterexample_extremal_ray
end Overnight.Cone
