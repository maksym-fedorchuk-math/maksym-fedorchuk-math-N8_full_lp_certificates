import Audit.Construction
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Audit

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The CRT diagonal need only be nonzero. The choices in the paper have diagonal one. -/
theorem crt_subset_support (p : ι → ℕ) (w : ι → ℤ)
    (diag : ∀ i, coords p (w i) i ≠ 0) (off : ∀ i j, j ≠ i → coords p (w j) i = 0)
    (S : Finset ι) : coordSupport (coords p (∑ j ∈ S, w j)) = S := by
  ext i
  simp only [coordSupport,Finset.mem_filter,Finset.mem_univ,true_and,coords,Int.cast_sum]
  change (∑ j ∈ S, coords p (w j) i) ≠ 0 ↔ i ∈ S
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single (s:=S) i (fun j _ h => off i j h) (by simp [hi])]
    exact iff_of_true (diag i) hi
  · rw [Finset.sum_eq_zero (s:=S) (fun j hj => off i j (by intro e; exact hi (e ▸ hj)))]
    simp [hi]

theorem lifted_at_subset (p : ι → ℕ) (w : ι → ℤ) (f : Finset ι → ℚ)
    (diag : ∀ i, coords p (w i) i ≠ 0) (off : ∀ i j, j ≠ i → coords p (w j) i = 0)
    (S : Finset ι) : lifted p f (∑ j ∈ S, w j) = f S := by
  unfold lifted; rw [crt_subset_support p w diag off]

/-- Congruence modulo each coordinate gives the same values for both functions. -/
theorem construction_congr (p : ι → ℕ) (cop : ∀ i j, i < j → (p i).Coprime (p j))
    (f : Finset ι → ℚ) (a b : ℤ) (h : ∀ i, a ≡ b [ZMOD (p i:ℤ)]) :
    lifted p f a = lifted p f b ∧ supertotal p a = supertotal p b := by
  constructor
  · have he : coords p a = coords p b := by
      funext i
      exact (ZMod.intCast_eq_intCast_iff ..).2 (h i)
    rw [lifted,lifted,he]
  · unfold supertotal
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => total_congr (h i))
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      apply total_congr
      rw [Nat.cast_mul]
      exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using cop i j (Finset.mem_filter.mp hj).2)).1 ⟨h i,h j⟩

theorem construction_periodic (p : ι → ℕ) (cop : ∀ i j, i < j → (p i).Coprime (p j))
    (f : Finset ι → ℚ) (a b : ℤ) (h : a ≡ b [ZMOD ((∏ i, p i : ℕ):ℤ)]) :
    lifted p f a = lifted p f b ∧ supertotal p a = supertotal p b := by
  apply construction_congr p cop f a b
  intro i
  apply h.of_dvd
  exact_mod_cast Finset.dvd_prod_of_mem p (Finset.mem_univ i)

theorem supertotal_even (p : ι → ℕ) (hp : ∀ i, 1 < p i) (x : ℤ) :
    supertotal p (-x) = supertotal p x := by
  have hpq (i j : ι) : 1 < p i*p j := by
    have := hp i; have := hp j; nlinarith
  simp only [supertotal,total_even (hp _),total_even (hpq _ _)]

/-- A normalized even F-nef extension on the cyclic group, presented by periodic
integer representatives. These are the group-function assertions of Lemma 4.1. -/
theorem cyclic_extension (p : ι → ℕ) (hp : ∀ i, 1 < p i)
    (cop : ∀ i j, i < j → (p i).Coprime (p j)) (f : Finset ι → ℚ)
    (f0 : f ∅ = 0) (hf : SetFNef f) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ t ≥ C,
      let F := fun x => lifted p f x+t*(supertotal p x : ℚ)
      F 0 = 0 ∧ (∀ x, F (-x) = F x) ∧
      (∀ a b, a ≡ b [ZMOD ((∏ i, p i : ℕ):ℤ)] → F a = F b) ∧
      ∀ a b c, 0 ≤ pairing F a b c := by
  obtain ⟨C,hC,H⟩ := main_perturbation p hp cop f f0 hf
  refine ⟨C,hC,?_⟩
  intro t ht
  dsimp only
  refine ⟨?_,?_,?_,H t ht⟩
  · simp [lifted,coordSupport,coords,supertotal,total,standard,quad,f0]
  · intro x; rw [lifted_even,supertotal_even p hp]
  · intro a b h
    obtain ⟨hf',hs⟩ := construction_periodic p cop f a b h
    rw [hf',hs]

end Audit
