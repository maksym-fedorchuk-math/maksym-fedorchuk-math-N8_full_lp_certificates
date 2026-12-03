import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

namespace Audit

/-- Arguments are integer representatives of classes modulo the modulus of f. -/
def pairing {R : Type*} [Add R] [Sub R] (f : ℤ → R) (a b c : ℤ) : R :=
  f a + f b + f c + f (a+b+c) - f (a+b) - f (a+c) - f (b+c)

def quad (m x : ℤ) := x * (m-x)
def standard (m x : ℤ) := quad m (x % m)

private theorem small (m x : ℤ) (hx : 0 ≤ x) (hlt : x < m) :
    standard m x = quad m x := by simp [standard, Int.emod_eq_of_lt hx hlt]

private theorem period (m x : ℤ) : standard m (x-m) = standard m x := by
  simp [standard, Int.sub_emod]

private theorem wrapTwo (m x : ℤ) (hx : 0 ≤ x) (hlt : x < 2*m) :
    standard m x = quad m x + 2*m*max 0 (x-m) := by
  by_cases h : x < m
  · rw [small m x hx h, max_eq_left (by omega : x-m ≤ 0)]; ring
  · rw [← period m x, small m (x-m) (by omega) (by omega),
        max_eq_right (by omega : 0 ≤ x-m)]; unfold quad; ring

private theorem wrapThree (m x : ℤ) (hx : 0 ≤ x) (hlt : x < 3*m) :
    standard m x = quad m x + 2*m*(max 0 (x-m) + max 0 (x-2*m)) := by
  by_cases h : x < 2*m
  · rw [wrapTwo m x hx h, max_eq_left (by omega : x-2*m ≤ 0)]; ring
  · rw [← period m x, wrapTwo m (x-m) (by omega) (by omega),
        max_eq_right (by omega : 0 ≤ x-m), max_eq_right (by omega : 0 ≤ x-m-m),
        max_eq_right (by omega : 0 ≤ x-2*m)]; unfold quad; ring

/-- The eight canonical distances in the standard-function formula. -/
def distance (m a b c d : ℤ) :=
  min (min (min a b) (min c d)) (min (min (m-a) (m-b)) (min (m-c) (m-d)))

private theorem pairCarries {m a b c : ℤ} (ha : 0 ≤ a) (ha' : a < m)
    (hb : 0 ≤ b) (hb' : b < m) (hc : 0 ≤ c) (hc' : c < m) :
    pairing (standard m) a b c = 2*m*
    (max 0 (a+b+c-m) + max 0 (a+b+c-2*m) -
      max 0 (a+b-m) - max 0 (a+c-m) - max 0 (b+c-m)) := by
  unfold pairing
  rw [small m a ha ha', small m b hb hb', small m c hc hc',
    wrapThree m (a+b+c) (by omega) (by omega), wrapTwo m (a+b) (by omega) (by omega),
    wrapTwo m (a+c) (by omega) (by omega), wrapTwo m (b+c) (by omega) (by omega)]
  unfold quad; ring

set_option maxHeartbeats 4000000 in
theorem standard_formula {m a b c d : ℤ} (hm : 0 < m)
    (ha : 0 ≤ a ∧ a < m) (hb : 0 ≤ b ∧ b < m)
    (hc : 0 ≤ c ∧ c < m) (hd : 0 ≤ d ∧ d < m) (hs : m ∣ a+b+c+d) :
    pairing (standard m) a b c =
    if a+b+c+d = m ∨ a+b+c+d = 3*m then 0 else 2*m*distance m a b c d := by
  rw [pairCarries ha.1 ha.2 hb.1 hb.2 hc.1 hc.2]
  obtain ⟨k,hk⟩ := hs
  have hk0 : 0 ≤ k := by
    by_contra! h
    have := mul_neg_of_pos_of_neg hm h
    omega
  have hk4 : k < 4 := by
    by_contra hn
    have h : 4 ≤ k := by omega
    have := mul_le_mul_of_nonneg_left h hm.le
    omega
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with h|h|h|h <;> subst k
  · have a0 : a = 0 := by simp only [mul_zero] at hk; omega
    have b0 : b = 0 := by simp only [mul_zero] at hk; omega
    have c0 : c = 0 := by simp only [mul_zero] at hk; omega
    have d0 : d = 0 := by simp only [mul_zero] at hk; omega
    subst a; subst b; subst c; subst d
    simp [distance, max_eq_left, min_eq_left, hm.le, hm.ne', show 0 ≤ 2*m by omega]
  · rw [if_pos (Or.inl (by omega))]
    apply mul_eq_zero_of_right
    omega
  · rw [if_neg (by omega)]
    congr 1
    apply le_antisymm
    · simp only [distance,le_min_iff]; omega
    · simp only [distance,min_le_iff]; omega
  · rw [if_pos (Or.inr (by omega))]
    apply mul_eq_zero_of_right
    omega

theorem standard_reduce (m a b c : ℤ) :
    pairing (standard m) (a%m) (b%m) (c%m) = pairing (standard m) a b c := by
  simp only [pairing, standard, Int.emod_emod, Int.add_emod_emod, Int.emod_add_emod]
  simp [Int.add_emod]

private theorem fourthDvd (m a b c : ℤ) : m ∣ a%m + b%m + c%m + (-(a+b+c))%m := by
  refine ⟨-(a/m + b/m + c/m + (-(a+b+c))/m), ?_⟩
  simp only [Int.emod_def]; ring

theorem standard_nonneg {m : ℤ} (hm : 0 < m) (a b c : ℤ) :
    0 ≤ pairing (standard m) a b c := by
  rw [← standard_reduce m, standard_formula hm
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩ (fourthDvd m a b c)]
  split_ifs
  · omega
  · apply mul_nonneg (by omega)
    have h (x : ℤ) := And.intro (Int.emod_nonneg x (by omega : m ≠ 0)) (Int.emod_lt_of_pos x hm)
    simp only [distance, le_min_iff]
    have := h a; have := h b; have := h c; have := h (-(a+b+c)); omega

end Audit
