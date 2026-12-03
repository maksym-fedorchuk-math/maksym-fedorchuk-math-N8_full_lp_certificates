import Audit.Cyclic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin

namespace Audit

abbrev Row := Fin 4
abbrev Mask := Finset Row

private def edge (e : Fin 6) : Mask :=
  match e.val with
  | 0 => {0,1} | 1 => {0,2} | 2 => {0,3}
  | 3 => {1,2} | 4 => {1,3} | _ => {2,3}

/-- With one distinguished row removed, at most one member of this column remains. -/
def separated (d : Row) (s : Mask) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ d → b ≠ d → a = b

instance (d : Row) (s : Mask) : Decidable (separated d s) := by
  unfold separated; infer_instance

private theorem classify : ∀ s : Mask, s.card ≠ 1 →
    (∀ r : Row, ∃ t : Row, t ∉ s ∧ t ≠ r) → s = ∅ ∨ ∃ e, s = edge e := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem star : ∀ used : Finset (Fin 6),
    (∀ r : Row, ∃ e ∈ used, r ∈ edge e) →
    (∀ e ∈ used, ∀ f ∈ used, ∃ r : Row, r ∉ edge e ∧ r ∉ edge f) →
    ∃ d : Row, ∀ e ∈ used, separated d (edge e) := by decide

theorem two_columns_miss : ∀ (d : Row) (s t : Mask),
    separated d s → separated d t → ∃ r : Row, r ∉ s ∧ r ∉ t := by decide

/-- Arbitrarily many coordinates. A column records the nonzero rows of one coordinate. -/
theorem support_criterion {ι : Type*} (col : ι → Mask)
    (covers : ∀ r, ∃ i, r ∈ col i) (balance : ∀ i, (col i).card ≠ 1) :
    (∀ i j, ∃ r : Row, r ∉ col i ∧ r ∉ col j) ↔
    ∃ d : Row, ∀ i, separated d (col i) := by
  classical
  constructor
  · intro h
    let used := Finset.univ.filter (fun e : Fin 6 => ∃ i, col i = edge e)
    have hu (e : Fin 6) : e ∈ used ↔ ∃ i, col i = edge e := by simp [used]
    have shape (i : ι) : col i = ∅ ∨ ∃ e, col i = edge e := by
      apply classify _ (balance i)
      intro r
      obtain ⟨j,hj⟩ := covers r
      obtain ⟨t,hi,ht⟩ := h i j
      exact ⟨t,hi,fun eq => ht (eq ▸ hj)⟩
    have coverE : ∀ r, ∃ e ∈ used, r ∈ edge e := by
      intro r
      obtain ⟨i,hi⟩ := covers r
      rcases shape i with empty|⟨e,he⟩
      · simp [empty] at hi
      · exact ⟨e,(hu _).2 ⟨i,he⟩,he ▸ hi⟩
    have pairE : ∀ e ∈ used, ∀ f ∈ used, ∃ r : Row, r ∉ edge e ∧ r ∉ edge f := by
      intro e he f hf
      obtain ⟨i,hi⟩ := (hu _).1 he
      obtain ⟨j,hj⟩ := (hu _).1 hf
      simpa [← hi, ← hj] using h i j
    obtain ⟨d,hd⟩ := star used coverE pairE
    refine ⟨d,fun i => ?_⟩
    rcases shape i with empty|⟨e,he⟩
    · simp [separated,empty]
    · rw [he]; exact hd e ((hu _).2 ⟨i,he⟩)
  · rintro ⟨d,hd⟩ i j
    exact two_columns_miss d _ _ (hd i) (hd j)

/-- A zero-sum coordinate cannot have precisely one nonzero entry. -/
theorem balanced_column {G : Type*} [AddCommGroup G] [DecidableEq G]
    (x : Row → G) (h : ∑ r, x r = 0) :
    (Finset.univ.filter (fun r => x r ≠ 0)).card ≠ 1 := by
  intro hc
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hc
  have hx : x r ≠ 0 := by
    have : r ∈ Finset.univ.filter (fun r => x r ≠ 0) := by rw [hr]; simp
    simpa using this
  apply hx
  rw [← h]
  symm
  apply Finset.sum_eq_single r
  · intro s _ hs
    by_contra hn
    have hh : s ∈ Finset.univ.filter (fun r => x r ≠ 0) := by simp [hn]
    simp [hr,hs] at hh
  · simp

/-- Combining nonnegative coordinate and two-coordinate summands. The two supplied
zero tests are exactly the cyclic total-function zero test after projection. -/
theorem supertotal_zero {ι : Type*} [Fintype ι] [LinearOrder ι] (col : ι → Mask)
    (covers : ∀ r, ∃ i, r ∈ col i) (balance : ∀ i, (col i).card ≠ 1)
    (single : ι → ℤ) (two : ι → ι → ℤ)
    (sn : ∀ i, 0 ≤ single i) (tn : ∀ i j, i < j → 0 ≤ two i j)
    (sz : ∀ i, single i = 0 ↔ ∃ r : Row, r ∉ col i)
    (tz : ∀ i j, i < j → (two i j = 0 ↔ ∃ r : Row, r ∉ col i ∧ r ∉ col j)) :
    ((∑ i, single i) + ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), two i j = 0)
    ↔ ∃ d : Row, ∀ i, separated d (col i) := by
  classical
  rw [← support_criterion col covers balance]
  have rowN (i : ι) : 0 ≤ ∑ j ∈ Finset.univ.filter (i < ·), two i j :=
    Finset.sum_nonneg (fun j hj => tn i j (Finset.mem_filter.mp hj).2)
  have hS := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sn i)
  have hT := Finset.sum_nonneg (s := Finset.univ) (fun i _ => rowN i)
  constructor
  · intro H
    have s0 : ∑ i, single i = 0 := by omega
    have t0 : ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), two i j = 0 := by omega
    have t (i j : ι) (ij : i < j) := by
      have ri := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => rowN i)).mp t0 i (Finset.mem_univ _)
      have ij0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => tn i j (Finset.mem_filter.mp hj).2)).mp ri j (by simp [ij])
      exact (tz i j ij).1 ij0
    intro i j
    rcases lt_trichotomy i j with ij|ij|ji
    · exact t i j ij
    · subst j
      obtain ⟨r,hr⟩ := (sz i).1 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sn i)).mp s0 i (Finset.mem_univ _))
      exact ⟨r,hr,hr⟩
    · obtain ⟨r,hj,hi⟩ := t j i ji
      exact ⟨r,hi,hj⟩
  · intro H
    have hs (i : ι) : single i = 0 := (sz i).2 (by obtain ⟨r,hi,_⟩ := H i i; exact ⟨r,hi⟩)
    have ht (i : ι) : (∑ j ∈ Finset.univ.filter (i < ·), two i j) = 0 :=
      Finset.sum_eq_zero (fun j hj => (tz i j (Finset.mem_filter.mp hj).2).2 (H i j))
    simp [hs,ht]

end Audit
