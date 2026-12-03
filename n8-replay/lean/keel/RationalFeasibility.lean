import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Fourier–Motzkin elimination over ℚ. A finite system of rational weak
linear inequalities has a rational solution whenever it has one in a
linearly ordered field, including ℝ. No polyhedral oracle is assumed. -/

namespace RationalFeasibility
open Finset

structure Aff (n : Nat) where
  constant : ℚ
  coeff : Fin n → ℚ

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def eval {n} (r : Aff n) (x : Fin n → K) : K :=
  r.constant + ∑ j, (r.coeff j : K) * x j

def tail {n} (r : Aff (n+1)) : Aff n := ⟨r.constant,fun j => r.coeff j.succ⟩
def scaleAdd {n} (c d : ℚ) (r s : Aff n) : Aff n :=
  ⟨c*r.constant + d*s.constant, fun j => c*r.coeff j + d*s.coeff j⟩
def origin {n} : Aff n := ⟨0,fun _ => 0⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem headTail {n} (r : Aff (n+1)) (x : Fin (n+1) → K) :
    eval r x = (r.coeff 0 : K) * x 0 + eval (tail r) (fun j => x j.succ) := by
  unfold eval tail
  rw [Fin.sum_univ_succ]
  ring

private theorem evalAdd {n} (c d : ℚ) (r s : Aff n) (x : Fin n → K) :
    eval (scaleAdd c d r s) x = (c : K)*eval r x + (d : K)*eval s x := by
  unfold eval scaleAdd
  simp only [Rat.cast_add,Rat.cast_mul,add_mul,mul_add,mul_assoc,Finset.sum_add_distrib,
    Finset.mul_sum]
  ring
omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem evalZero {n} (x : Fin n → K) : eval origin x = 0 := by simp [eval, origin]

def proj {n} {E : Type*} (rs : E → Aff (n+1)) : E ⊕ (E × E) → Aff n
  | .inl i => if (rs i).coeff 0 = 0 then tail (rs i) else origin
  | .inr (i,j) =>
    if 0 < (rs i).coeff 0 ∧ (rs j).coeff 0 < 0 then
      scaleAdd (-(rs j).coeff 0) ((rs i).coeff 0) (tail (rs i)) (tail (rs j))
    else origin

private theorem project_point {n} {E : Type*} (rs : E → Aff (n+1)) (x : Fin (n+1) → K)
    (hx : ∀ i, 0 ≤ eval (rs i) x) :
    ∀ i, 0 ≤ eval (proj rs i) (fun j => x j.succ) := by
  intro e
  cases e with
  | inl i =>
    rw [proj]
    split
    · next h => simpa [headTail (rs i) x,h] using hx i
    · rw [evalZero]
  | inr ij =>
    rcases ij with ⟨i,j⟩
    rw [proj]
    split
    · next h =>
        have hi : (0 : K) < ((rs i).coeff 0 : K) := by exact_mod_cast h.1
        have hj : (0 : K) < -((rs j).coeff 0 : K) := neg_pos.mpr (by exact_mod_cast h.2)
        have ei := mul_nonneg (hx i) hj.le
        have ej := mul_nonneg (hx j) hi.le
        rw [headTail] at ei ej
        rw [evalAdd, Rat.cast_neg]
        nlinarith only [ei,ej]
    · rw [evalZero]

private theorem between (lower upper : Finset ℚ)
    (h : ∀ l ∈ lower, ∀ u ∈ upper, l ≤ u) :
    ∃ z : ℚ, (∀ l ∈ lower, l ≤ z) ∧ (∀ u ∈ upper, z ≤ u) := by
  by_cases hl : lower.Nonempty
  · exact ⟨lower.max' hl,fun l hmem => Finset.le_max' _ _ hmem,
      h _ (Finset.max'_mem _ hl)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hl]
    by_cases hu : upper.Nonempty
    · exact ⟨upper.min' hu,by simp,fun u hmem => Finset.min'_le _ _ hmem⟩
    · exact ⟨0,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp hu]⟩

private theorem lift_point {n} {E : Type*} [Fintype E] (rs : E → Aff (n+1)) (y : Fin n → ℚ)
    (hy : ∀ i, 0 ≤ eval (proj rs i) y) : ∃ x : Fin (n+1) → ℚ, ∀ i, 0 ≤ eval (rs i) x := by
  classical
  let c := fun i => (rs i).coeff 0
  let v := fun i => eval (tail (rs i)) y
  let L := (univ.filter fun i => 0 < c i).image fun i => -(v i) / c i
  let U := (univ.filter fun i => c i < 0).image fun i => v i / -(c i)
  have separated : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
    intro l hl u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have fromproj := hy (Sum.inr (i,j))
    rw [proj, if_pos ⟨hi',hj'⟩, evalAdd] at fromproj
    simp only [Rat.cast_id] at fromproj
    rw [div_le_div_iff₀ hi' (neg_pos.mpr hj')]
    dsimp [c,v] at *
    linarith only [fromproj]
  obtain ⟨q,hL,hU⟩ := between L U separated
  refine ⟨Fin.cons q y, ?_⟩
  intro i
  rw [headTail]
  simp only [Fin.cons_zero, Fin.cons_succ, Rat.cast_id]
  change 0 ≤ c i * q + v i
  rcases lt_trichotomy (c i) 0 with h | h | h
  · have hu : v i / -(c i) ∈ U := Finset.mem_image.mpr ⟨i,by simp [h],rfl⟩
    have bnd := (le_div_iff₀ (neg_pos.mpr h)).mp (hU _ hu)
    linarith only [bnd]
  · have hz := hy (Sum.inl i)
    rw [proj,if_pos h] at hz
    simpa [h,v] using hz
  · have hl : -(v i) / c i ∈ L := Finset.mem_image.mpr ⟨i,by simp [h],rfl⟩
    have bnd := (div_le_iff₀ h).mp (hL _ hl)
    linarith only [bnd]

universe u
theorem rational_point (n : Nat) {E : Type u} [Fintype E] (rs : E → Aff n) :
    (∃ x : Fin n → K, ∀ i, 0 ≤ eval (rs i) x) →
    (∃ y : Fin n → ℚ, ∀ i, 0 ≤ eval (rs i) y) := by
  induction n generalizing E with
  | zero =>
    rintro ⟨x,h⟩
    refine ⟨fun _ => 0, fun i => ?_⟩
    have bound := h i
    simp [eval] at bound ⊢
    exact_mod_cast bound
  | succ n ih =>
    rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := ih (proj rs) ⟨_, project_point rs x hx⟩
    exact lift_point rs y hy

/-- Inequality representation of membership of a rational target d in the
cone spanned by the columns of the rational matrix M. -/
def coneRows {n} {E : Type*} (M : E → Fin n → ℚ) (d : E → ℚ) :
    Fin n ⊕ (E ⊕ E) → Aff n
  | .inl j => ⟨0,fun k => if k = j then 1 else 0⟩
  | .inr (.inl i) => ⟨-(d i),M i⟩
  | .inr (.inr i) => ⟨d i,fun k => -(M i k)⟩

private theorem coneRows_iff {n} {E : Type*} (M : E → Fin n → ℚ) (d : E → ℚ)
    (x : Fin n → K) :
    (∀ i, 0 ≤ eval (coneRows M d i) x) ↔
    ((∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, (M i j : K)*x j = (d i : K)) := by
  have coord (j : Fin n) : eval (coneRows M d (Sum.inl j)) x = x j := by
    simp [eval, coneRows, apply_ite, ite_mul]
  have pos (i : E) : eval (coneRows M d (Sum.inr (Sum.inl i))) x =
      -(d i : K) + ∑ j, (M i j : K)*x j := by simp [eval, coneRows]
  have neg (i : E) : eval (coneRows M d (Sum.inr (Sum.inr i))) x =
      (d i : K) - ∑ j, (M i j : K)*x j := by simp [eval, coneRows, Finset.sum_neg_distrib,sub_eq_add_neg]
  constructor
  · intro h
    refine ⟨fun j => (coord j) ▸ h (.inl j),fun i => ?_⟩
    have above := h (.inr (.inl i))
    have below := h (.inr (.inr i))
    rw [pos] at above
    rw [neg] at below
    linarith
  · rintro ⟨h1,h2⟩ i
    rcases i with j | (i|i)
    · simpa [coord] using h1 j
    · rw [pos, h2]; simp
    · rw [neg, h2]; simp

/-- A rational numerical divisor admitting a real nonnegative boundary
expansion also admits a rational nonnegative boundary expansion. The rows of
M are coordinates in a rational basis of divisor classes. -/
theorem rational_conic_coefficients {n} {E : Type*} [Fintype E]
    (M : E → Fin n → ℚ) (d : E → ℚ)
    (hx : ∃ x : Fin n → K, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, (M i j : K)*x j = (d i : K)) :
    ∃ y : Fin n → ℚ, (∀ j, 0 ≤ y j) ∧ ∀ i, ∑ j, M i j * y j = d i := by
  obtain ⟨x,h⟩ := hx
  obtain ⟨y,hy⟩ := rational_point n (coneRows M d) ⟨x, (coneRows_iff M d x).mpr h⟩
  exact ⟨y, by simpa only [Rat.cast_id] using (coneRows_iff M d y).mp hy⟩

end RationalFeasibility
#print axioms RationalFeasibility.rational_point

#print axioms RationalFeasibility.rational_conic_coefficients
