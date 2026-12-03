import Audit.Consequences
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Replicate

/-! Section 5, the induction on the number of parts. Multisets make the
freedom to reorder the marked points explicit. -/
namespace Audit.Partitions

theorem merge_induction (E : Multiset ℕ → Prop) (strict : ∀ s, s.Nodup → E s)
    (split : ∀ a s, E ((a+a) ::ₘ s) → E (a ::ₘ a ::ₘ s)) (s : Multiset ℕ) : E s := by
  suffices ∀ n t, t.card = n → E t from this _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t size
    by_cases h : t.Nodup
    · exact strict t h
    · rw [Multiset.nodup_iff_ne_cons_cons] at h
      push_neg at h
      obtain ⟨a, t, rfl⟩ := h
      apply split
      apply ih _ _ _ rfl
      simp at size ⊢
      omega

private theorem spaced_of_sorted (l : List ℕ) (b : ℕ) (nodup : l.Nodup)
    (ord : l.Pairwise (· ≤ ·)) (lo : ∀ x ∈ l, b ≤ x) : Spaced b l := by
  induction l generalizing b with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nodup
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ord
    refine ⟨lo _ (by simp), ih _ hn tail ?_⟩
    intro y hy
    have le := head y hy
    have ne : x ≠ y := fun e => hx (e ▸ hy)
    omega

theorem strict_card_cutoff (s : Multiset ℕ) (k : ℕ) (nd : s.Nodup)
    (pos : ∀ x ∈ s, 0 < x) (bound : 2*s.sum < (k+1)*(k+2)) : s.card ≤ k := by
  let l := s.sort (· ≤ ·)
  have hl : (↑l : Multiset ℕ) = s := Multiset.sort_eq _ _
  have hn : l.Nodup := by simpa only [← Multiset.coe_nodup, hl] using nd
  have po : ∀ x ∈ l, 1 ≤ x := by simpa [l] using pos
  have sp := spaced_of_sorted l 1 hn (Multiset.sort_sorted _ _) po
  have hs : l.sum = s.sum := by rw [← hl, Multiset.sum_coe]
  simpa [l] using strict_partition_cutoff l k sp (hs ▸ bound)

/-- Once every positive partition of at most k parts has the desired property,
and splitting a doubled part preserves it, every positive partition of
total below the next triangular number has it. -/
theorem bounded_partition_ascent (E : Multiset ℕ → Prop) (k : ℕ)
    (small : ∀ s, (∀ x ∈ s, 0 < x) → 2*s.sum < (k+1)*(k+2) → s.card ≤ k → E s)
    (split : ∀ a t, 0 < a → (∀ x ∈ t, 0 < x) →
      E ((a+a) ::ₘ t) → E (a ::ₘ a ::ₘ t))
    (s : Multiset ℕ) (pos : ∀ x ∈ s, 0 < x) (bound : 2*s.sum < (k+1)*(k+2)) : E s := by
  apply merge_induction (fun t => (∀ x ∈ t, 0 < x) → 2*t.sum < (k+1)*(k+2) → E t) _ _ s pos bound
  · intro t nd pos bound
    exact small t pos bound (strict_card_cutoff t k nd pos bound)
  · intro a t ih pos bound
    have ha : 0 < a := pos _ (by simp)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => pos x (by simp [hx])
    apply split a t ha ht
    apply ih
    · intro x hx
      rcases Multiset.mem_cons.mp hx with e|h
      · subst x
        omega
      · exact ht _ h
    · simpa [add_assoc] using bound

/-- Proposition 5.1 at a fixed n, stated for a property of its positive
partitions. A stable-moduli application assigns True to the cases of length
below three; the three-part pullback is a divisor on a point. -/
theorem strict_reduction (n : ℕ) (E : Multiset ℕ → Prop)
    (split : ∀ a t, 0 < a → (∀ x ∈ t, 0 < x) → a+(a+t.sum) = n →
      E ((a+a) ::ₘ t) → E (a ::ₘ a ::ₘ t)) :
    (∀ s, (∀ x ∈ s, 0 < x) → s.sum = n → E s) ↔
    (∀ s, (∀ x ∈ s, 0 < x) → s.sum = n → s.Nodup → E s) := by
  constructor
  · exact fun h s pos hs _ => h s pos hs
  · intro h s
    apply merge_induction (fun t => (∀ x ∈ t, 0 < x) → t.sum = n → E t) _ _ s
    · exact fun t nd pos hs => h t pos hs nd
    · intro a t ih pos hs
      have ha : 0 < a := pos _ (by simp)
      have ht : ∀ x ∈ t, 0 < x := fun x hx => pos x (by simp [hx])
      apply split a t ha ht (by simpa using hs)
      apply ih
      · intro x hx
        rcases Multiset.mem_cons.mp hx with e|hx
        · subst x
          omega
        · exact ht _ hx
      · simpa [add_assoc] using hs

/-- The concrete k = 8 application underlying Corollary 1.5. -/
theorem through_44 (E : Multiset ℕ → Prop)
    (small : ∀ s, (∀ x ∈ s, 0 < x) → s.sum ≤ 44 → s.card ≤ 8 → E s)
    (split : ∀ a t, 0 < a → (∀ x ∈ t, 0 < x) →
      E ((a+a) ::ₘ t) → E (a ::ₘ a ::ₘ t))
    (s : Multiset ℕ) (pos : ∀ x ∈ s, 0 < x) (hs : s.sum ≤ 44) : E s := by
  apply bounded_partition_ascent E 8 _ split s pos (by omega)
  intro t ht hn hc
  apply small t ht _ hc
  omega

end Audit.Partitions
