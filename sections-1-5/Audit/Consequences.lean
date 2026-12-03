import Audit.Cyclic

namespace Audit

/-- The coefficient of the cut separating two distinct labels. -/
theorem keel_cut (i j : Bool) :
    (if i then (1:ℤ) else 0) + (if j then 1 else 0) -
      2*(if i && j then 1 else 0) = if i != j then 1 else 0 := by
  cases i <;> cases j <;> decide

theorem zero_argument (f : ℤ → ℚ) (h : f 0 = 0) (a b : ℤ) :
    pairing f 0 a b = 0 := by simp [pairing,h]; ring

theorem zero_fourth (f : ℤ → ℚ) (h : f 0 = 0) (even : ∀ t, f (-t) = f t) (a b : ℤ) :
    pairing f a b (-(a+b)) = 0 := by
  unfold pairing
  rw [show a+b+ -(a+b) = 0 by ring, h, even,
    show a+ -(a+b) = -b by ring, show b+ -(a+b) = -a by ring, even, even]
  ring

theorem pairing_linear (f g : ℤ → ℚ) (t : ℚ) (a b c : ℤ) :
    pairing (fun x => f x + t*g x) a b c = pairing f a b c + t*pairing g a b c := by
  unfold pairing; ring

/-- One rational constant works on the entire finite list of triples. -/
theorem finite_perturbation {ι : Type*} (l : List ι) (u v : ι → ℚ)
    (hn : ∀ i ∈ l, 0 ≤ v i) (hz : ∀ i ∈ l, v i = 0 → 0 ≤ u i) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ t ≥ C, ∀ i ∈ l, 0 ≤ u i + t*v i := by
  induction l with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨C,hC,good⟩ := ih (fun j hj => hn j (by simp [hj]))
      (fun j hj => hz j (by simp [hj]))
    refine ⟨max C (-u i / v i), le_trans hC (le_max_left ..), ?_⟩
    intro t ht j hj
    rcases List.mem_cons.mp hj with e|e
    · subst j
      rcases (hn i (by simp)).eq_or_lt with h|h
      · simpa [← h] using hz i (by simp) h.symm
      · have H := (div_le_iff₀ h).mp (le_trans (le_max_right ..) ht)
        linarith
    · exact good t (le_trans (le_max_left ..) ht) _ e

/-- The separated cut in the split-weight construction (all entries in ℚ). -/
theorem split_cut (cut a aa A B target : ℚ)
    (oldCuts : a-aa/2+A/2+B/2 ≤ cut) (F : 0 ≤ A+B+2*a-2*target-aa) :
    target ≤ cut := by linarith

theorem split_singleton (a aa : ℚ) : a-aa/2+aa/2 = a := by ring

/-- Edge sums from the two old cuts after the merged vertex is split. -/
theorem split_weighted_cut (cross left right a aa A B target : ℚ)
    (oldLeft : A ≤ cross+left) (oldRight : B ≤ cross+right)
    (F : 0 ≤ A+B+2*a-2*target-aa) :
    target ≤ cross+(left+right)/2+a-aa/2 := by linarith

theorem unsplit_cut (preserved merged : ℚ) :
    preserved+merged/2+merged/2 = preserved+merged := by ring

/-- Strict positive parts in increasing order, with a lower bound for the first. -/
def Spaced (b : ℕ) : List ℕ → Prop
  | [] => True
  | x::xs => b ≤ x ∧ Spaced (x+1) xs

theorem strict_sum_bound (xs : List ℕ) (b : ℕ) (h : Spaced (b+1) xs) :
    xs.length*(xs.length+1) + 2*b*xs.length ≤ 2*xs.sum := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := h
    have H := ih x h2
    have K := Nat.mul_le_mul_right xs.length h1
    simp only [List.length_cons,List.sum_cons]
    nlinarith

theorem strict_partition_cutoff (xs : List ℕ) (k : ℕ) (h : Spaced 1 xs)
    (hn : 2*xs.sum < (k+1)*(k+2)) : xs.length ≤ k := by
  have H := strict_sum_bound xs 0 h
  by_contra! hh
  have K := Nat.mul_le_mul (show k+1 ≤ xs.length by omega)
    (show k+2 ≤ xs.length+1 by omega)
  omega

theorem genus_arithmetic : (8+1)*(8+2)/2-1 = (44:ℕ) := by decide

/-- With a fixed separating functional, rescaling improves the negative objective. -/
theorem critical_rescale {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (old val den : K) (h : old < 0) (hv : val ≤ old)
    (hd : 0 < den) (h1 : den < 1) : val/den < old := by
  apply (div_lt_iff₀ hd).2
  nlinarith [mul_neg_of_neg_of_pos h (sub_pos.mpr h1)]

end Audit
