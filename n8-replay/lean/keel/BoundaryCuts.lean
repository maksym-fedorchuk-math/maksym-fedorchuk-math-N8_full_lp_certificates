import EffectiveBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Write the cut flow in the Effective Boundary Lemma as the ordered sum over
the two sides. A complementary pair of proper cuts still indexes just one
boundary generator. The full finite-cut criterion also accounts for both
orientations, empty sides and singletons. -/
namespace KeelBalance.EffectiveBoundary
open Finset
variable {I B : Type*} [Fintype I] [LinearOrder I]

def cutSide (side : B → I → Bool) (k : Cuts I B) : Finset I :=
  univ.filter (fun i => sideOf side k i = true)

@[simp] theorem mem_cutSide (side : B → I → Bool) (k : Cuts I B) (i : I) :
    i ∈ cutSide side k ↔ sideOf side k i = true := by simp [cutSide]

@[simp] theorem singleton_cutSide (side : B → I → Bool) (i : I) :
    cutSide side (.inl i) = {i} := by ext j; simp [sideOf]

/-- Extend the weight on each strictly increasing pair to a symmetric function
of two vertices, with value zero on the diagonal. -/
def undirectedValue (w : Edge I → ℚ) (i j : I) : ℚ :=
  ∑ e : Edge I, ((if i=e.1.1 ∧ j=e.1.2 then w e else 0) +
    (if j=e.1.1 ∧ i=e.1.2 then w e else 0))

theorem undirectedValue_comm (w : Edge I → ℚ) (i j : I) :
    undirectedValue w i j = undirectedValue w j i := by
  unfold undirectedValue
  apply Finset.sum_congr rfl
  intro e _
  exact add_comm _ _

theorem undirectedValue_lt (w : Edge I → ℚ) {i j : I} (h : i<j) :
    undirectedValue w i j = w ⟨(i,j),h⟩ := by
  unfold undirectedValue
  rw [Finset.sum_eq_single (⟨(i,j),h⟩ : Edge I)]
  · simp [ne_of_lt h,Ne.symm (ne_of_lt h)]
  · intro e _ other
    have hn : ¬ (i=e.1.1 ∧ j=e.1.2) := by
      rintro ⟨rfl,rfl⟩
      exact other (Subtype.ext (Prod.ext rfl rfl))
    have hn' : ¬ (j=e.1.1 ∧ i=e.1.2) := by
      rintro ⟨rfl,rfl⟩
      exact (not_lt_of_ge (le_of_lt e.2)) h
    simp [hn,hn']
  · simp

theorem restrict_weight {v : I → I → ℚ} (sym : ∀ i j, v i j = v j i) {i j : I} (h : i≠j) :
    undirectedValue (fun e : Edge I => v e.1.1 e.1.2) i j = v i j := by
  rcases lt_or_gt_of_ne h with lt | gt
  · exact undirectedValue_lt _ lt
  · rw [undirectedValue_comm,undirectedValue_lt _ gt]; exact sym j i

/-- The ordered double sum appearing in the paper, with one endpoint per side. -/
def graphCut (v : I → I → ℚ) (C : Finset I) : ℚ := ∑ i ∈ C, ∑ j ∈ Cᶜ, v i j

theorem graphCut_compl {v : I → I → ℚ} (sym : ∀ i j, v i j = v j i) (C : Finset I) :
    graphCut v Cᶜ = graphCut v C := by
  unfold graphCut
  rw [compl_compl,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact sym _ _

private theorem atomic_cut (C : Finset I) (x y : I) (q : ℚ) :
    (∑ i ∈ C, ∑ j ∈ Cᶜ, if i=x ∧ j=y then q else 0) =
    if x∈C ∧ y∉C then q else 0 := by
  have row (i : I) : (∑ j ∈ Cᶜ, if i=x ∧ j=y then q else 0) =
      if i=x ∧ y∉C then q else 0 := by
    by_cases hi : i=x <;> simp [hi]
  simp_rw [row]
  by_cases hy : y∈C <;> simp [hy]

theorem flow_eq_cross (side : B → I → Bool) (w : Edge I → ℚ) (k : Cuts I B) :
    flow side w k = graphCut (undirectedValue w) (cutSide side k) := by
  let C := cutSide side k
  let atom (i j : I) (e : Edge I) : ℚ :=
    (if i=e.1.1 ∧ j=e.1.2 then w e else 0) +
    (if i=e.1.2 ∧ j=e.1.1 then w e else 0)
  calc flow side w k = ∑ e : Edge I, ∑ i ∈ C, ∑ j ∈ Cᶜ, atom i j e := by
        unfold flow
        apply Finset.sum_congr rfl
        intro e _
        simp only [atom,Finset.sum_add_distrib,atomic_cut]
        cases hx : sideOf side k e.1.1 <;> cases hy : sideOf side k e.1.2 <;>
          simp [crosses,C,hx,hy]
    _ = ∑ i ∈ C, ∑ j ∈ Cᶜ, ∑ e : Edge I, atom i j e := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _ = graphCut (undirectedValue w) (cutSide side k) := by
        dsimp only [atom,graphCut,undirectedValue,C]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro e _
        by_cases a : i=e.1.2 <;> by_cases b : j=e.1.1 <;> simp [a,b]

theorem graphCut_restrict {v : I → I → ℚ} (sym : ∀ i j, v i j = v j i) (C : Finset I) :
    graphCut (undirectedValue (fun e : Edge I => v e.1.1 e.1.2)) C = graphCut v C := by
  unfold graphCut
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact restrict_weight sym (fun eq => Finset.mem_compl.mp hj (eq ▸ hi))

/-- This is surjectivity up to the chosen orientation on genuine proper
partitions. The boundary presentation continues to use its original indices. -/
def coversProper (side : B → I → Bool) : Prop :=
  ∀ C : Finset I, 2 ≤ C.card → 2 ≤ Cᶜ.card →
    ∃ j : B, cutSide side (.inr j) = C ∨ cutSide side (.inr j) = Cᶜ

def cutCoefficients (side : B → I → Bool) (t : Finset I → ℚ) : Cuts I B → ℚ
  | .inl i => t {i}
  | .inr b => t (cutSide side (.inr b))

/-- Effective boundary for a complementary-invariant normalized threshold is
equivalent to the inequalities on all finite vertex subsets. -/
theorem effective_iff_graph_cuts (side : B → I → Bool) (cover : coversProper side)
    (t : Finset I → ℚ) (empty : t ∅=0) (compl : ∀ C, t Cᶜ=t C) :
    effectiveBoundary side (cutCoefficients side t) ↔
    ∃ v : I → I → ℚ, (∀ i j, v i j = v j i) ∧
      (∀ C : Finset I, t C ≤ graphCut v C) ∧ (∀ i, graphCut v {i} = t {i}) := by
  rw [effective_iff_cut_bounds]
  constructor
  · rintro ⟨w,h₁,h₂⟩
    let v := undirectedValue w
    have sym : ∀ i j, v i j = v j i := undirectedValue_comm w
    have sing (i : I) : graphCut v {i} = t {i} := by
      simpa [flow_eq_cross,cutCoefficients,v] using h₁ i
    have bound (j : B) : t (cutSide side (.inr j)) ≤ graphCut v (cutSide side (.inr j)) := by
      simpa [flow_eq_cross,cutCoefficients,v] using h₂ j
    have small (C : Finset I) (size : C.card < 2) : t C ≤ graphCut v C := by
      by_cases z : C.card = 0
      · have hc := Finset.card_eq_zero.mp z
        simp [hc,empty,graphCut]
      · have one : C.card = 1 := by omega
        obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
        exact (sing i).ge
    refine ⟨v,sym,?_,sing⟩
    intro C
    by_cases h : 2 ≤ C.card
    · by_cases u : 2 ≤ Cᶜ.card
      · obtain ⟨j,hj|hj⟩ := cover C h u
        · simpa only [hj] using bound j
        · simpa only [hj,compl,graphCut_compl sym] using bound j
      · simpa only [compl,graphCut_compl sym] using small Cᶜ (lt_of_not_ge u)
    · exact small C (lt_of_not_ge h)
  · rintro ⟨v,sym,h,sing⟩
    refine ⟨fun e => v e.1.1 e.1.2,?_,?_⟩
    · intro i
      simpa only [flow_eq_cross,singleton_cutSide,graphCut_restrict sym,cutCoefficients] using sing i
    · intro j
      simpa only [flow_eq_cross,graphCut_restrict sym,cutCoefficients] using h (cutSide side (.inr j))

variable {G : Type*} [AddCommGroup G]

/-- A finite graph weighing criterion for the mass thresholds in Section 5.
The evenness of f and total mass zero give complementarity, and f(0)=0 gives
the inequalities for the empty and full cuts. -/
theorem effective_iff_graph_mass (side : B → I → Bool) (cover : coversProper side)
    (f : G → ℚ) (zero : f 0=0) (even : ∀ a, f (-a)=f a)
    (a : I → G) (total : ∑ i, a i = 0) :
    effectiveBoundary side (cutCoefficients side (fun C => f (∑ i ∈ C, a i))) ↔
    ∃ v : I → I → ℚ, (∀ i j, v i j = v j i) ∧
      (∀ C : Finset I, f (∑ i ∈ C, a i) ≤ graphCut v C) ∧
      (∀ i, graphCut v {i} = f (a i)) := by
  have comp (C : Finset I) : f (∑ i ∈ Cᶜ, a i) = f (∑ i ∈ C, a i) := by
    have h : (∑ i ∈ C, a i) + (∑ i ∈ Cᶜ, a i) = 0 := (C.sum_add_sum_compl a).trans total
    have eq : (∑ i ∈ Cᶜ, a i) = -(∑ i ∈ C, a i) := eq_neg_of_add_eq_zero_right h
    rw [eq,even]
  simpa using effective_iff_graph_cuts side cover (fun C => f (∑ i ∈ C, a i))
    (by simpa using zero) comp

/-- Canonical once-only indexing for the proper unordered boundaries. Take the
unique side which omits a distinguished marking. -/
abbrev ProperAt (t : I) :=
  {C : Finset I // t∉C ∧ 2≤C.card ∧ 2≤Cᶜ.card}

def rootedSide (t : I) (j : ProperAt t) (i : I) := decide (i∈j.val)

@[simp] theorem cutSide_root (t : I) (j : ProperAt t) :
    cutSide (rootedSide t) (.inr j) = j.val := by
  ext i
  simp [sideOf,rootedSide]

theorem root_covers (t : I) : coversProper (rootedSide t) := by
  intro C hl hr
  by_cases h : t∈C
  · refine ⟨⟨Cᶜ,by simpa using h,hr,by simpa using hl⟩,Or.inr ?_⟩
    exact cutSide_root t _
  · exact ⟨⟨C,h,hl,hr⟩,Or.inl (cutSide_root t _)⟩

theorem rooted_unique (t : I) (j k : ProperAt t)
    (same : j.val=k.val ∨ j.val=k.valᶜ) : j=k := by
  rcases same with direct | flipped
  · exact Subtype.ext direct
  · have ht : t∈j.val := flipped.symm ▸ (Finset.mem_compl.mpr k.property.1)
    exact (j.property.1 ht).elim

theorem rooted_effective_iff_graph_mass (t : I) (f : G → ℚ) (zero : f 0=0)
    (even : ∀ a, f (-a)=f a) (a : I → G) (total : ∑ i, a i = 0) :
    effectiveBoundary (rootedSide t)
      (cutCoefficients (rootedSide t) (fun C => f (∑ i ∈ C, a i))) ↔
    ∃ v : I → I → ℚ, (∀ i j, v i j = v j i) ∧
      (∀ C : Finset I, f (∑ i ∈ C, a i) ≤ graphCut v C) ∧
      (∀ i, graphCut v {i} = f (a i)) :=
  effective_iff_graph_mass (rootedSide t) (root_covers t) f zero even a total

#print axioms flow_eq_cross
#print axioms effective_iff_graph_mass
#print axioms rooted_effective_iff_graph_mass
end KeelBalance.EffectiveBoundary
