import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite linear programming with weak inequalities over any ordered field.
Projection by Fourier–Motzkin elimination proves attainment of a bounded scalar objective.
No completeness/topology assumption on the field, and no LP assumptions. -/

namespace Overnight
namespace Polyhedron

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem row_lower {a b t : K} (h : a < 0) :
    a*t + b ≤ 0 ↔ b/(-a) ≤ t := by
  rw [div_le_iff₀ (neg_pos.mpr h)]
  constructor <;> intro H <;> linarith [mul_comm t a]
private theorem row_upper {a b t : K} (h : 0 < a) :
    a*t + b ≤ 0 ↔ t ≤ (-b)/a := by
  rw [le_div_iff₀ h]
  constructor <;> intro H <;> linarith [mul_comm t a]

/-- Feasibility of one eliminated variable is precisely compatibility of every lower/upper
pair and all constant rows. Both one-sided and empty systems are covered. -/
theorem interval_project {I : Type*} [Fintype I] (a b : I → K) :
    (∃ t : K, ∀ i, a i*t+b i ≤ 0) ↔
    (∀ i, a i=0 → b i ≤ 0) ∧
    (∀ i j, a i<0 → 0<a j → b i/(-a i) ≤ (-b j)/(a j)) := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i hi => by simpa [hi] using ht i, fun i j hi hj =>
      ((row_lower hi).1 (ht i)).trans ((row_upper hj).1 (ht j))⟩
  · rintro ⟨flat, meet⟩
    let lo := Finset.univ.filter (fun i => a i < 0)
    let up := Finset.univ.filter (fun i => 0 < a i)
    by_cases hl : lo.Nonempty
    · obtain ⟨m, hm, best⟩ := lo.exists_max_image (fun i => b i/(-a i)) hl
      refine ⟨b m/(-a m), fun i => ?_⟩
      rcases lt_trichotomy (a i) 0 with hi|hi|hi
      · exact (row_lower hi).2 (best _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
      · simpa [hi] using flat i hi
      · exact (row_upper hi).2 (meet m i (Finset.mem_filter.mp hm).2 hi)
    · by_cases hu : up.Nonempty
      · obtain ⟨m, hm, best⟩ := up.exists_min_image (fun i => (-b i)/(a i)) hu
        refine ⟨(-b m)/(a m), fun i => ?_⟩
        rcases lt_trichotomy (a i) 0 with hi|hi|hi
        · exact (hl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim
        · simpa [hi] using flat i hi
        · exact (row_upper hi).2 (best _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
      · refine ⟨0, fun i => ?_⟩
        have h : a i = 0 := by
          rcases lt_trichotomy (a i) 0 with hi|hi|hi
          · exact (hl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim
          · exact hi
          · exact (hu ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim
        simpa using flat i h

/-- Once all auxiliary variables are gone, the least upper constraint is attained. -/
private theorem interval_max {I : Type*} [Fintype I] (a b : I → K)
    (feasible : ∃ t, ∀ i, a i*t+b i ≤ 0)
    (bounded : ∃ M : K, ∀ t, (∀ i, a i*t+b i ≤ 0) → t ≤ M) :
    ∃ t, (∀ i, a i*t+b i ≤ 0) ∧ ∀ s, (∀ i, a i*s+b i ≤ 0) → s ≤ t := by
  classical
  obtain ⟨s, hs⟩ := feasible
  obtain ⟨M, bound⟩ := bounded
  let up := Finset.univ.filter (fun i => 0 < a i)
  have ex : up.Nonempty := by
    by_contra no
    have inc : ∀ i, a i*(M+1)+b i ≤ 0 := by
      intro i
      have hn : a i ≤ 0 := le_of_not_gt (fun h => no ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
      apply le_trans _ (hs i)
      apply add_le_add_right
      exact mul_le_mul_of_nonpos_left (by linarith [bound s hs]) hn
    linarith [bound (M+1) inc]
  obtain ⟨m, hm, best⟩ := up.exists_min_image (fun i => (-b i)/(a i)) ex
  have pos : 0 < a m := (Finset.mem_filter.mp hm).2
  have sm := (row_upper pos).1 (hs m)
  refine ⟨_, fun i => ?_, fun t ht => (row_upper pos).1 (ht m)⟩
  rcases lt_or_ge 0 (a i) with h|h
  · exact (row_upper h).2 (best _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · exact (add_le_add_right (mul_le_mul_of_nonpos_left sm h) _).trans (hs i)

structure Row (K : Type*) (n : ℕ) where
  constant : K
  objective : K
  coeff : Fin n → K

def Row.eval {n : ℕ} (r : Row K n) (t : K) (v : Fin n → K) : K :=
  r.constant + r.objective*t + ∑ j, r.coeff j * v j

def imp {I : Type*} {n : ℕ} (r : I → Row K n) (t : K) : Prop :=
  ∃ v : Fin n → K, ∀ i, (r i).eval t v ≤ 0

private def zrow (n : ℕ) : Row K n := ⟨0,0,fun _ => 0⟩
private def tailRow {n : ℕ} (r : Row K (n+1)) : Row K n :=
  ⟨r.constant,r.objective,fun i => r.coeff i.succ⟩

private def combine {n : ℕ} (a b : K) (r s : Row K n) : Row K n :=
  ⟨a*r.constant+b*s.constant, a*r.objective+b*s.objective, fun i => a*r.coeff i+b*s.coeff i⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval_combine {n : ℕ} (a b : K) (r s : Row K n) (t : K) (v : Fin n → K) :
    (combine a b r s).eval t v = a*r.eval t v + b*s.eval t v := by
  simp only [Row.eval, combine, add_mul, mul_assoc, Finset.sum_add_distrib, ←Finset.mul_sum]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval_split {n : ℕ} (r : Row K (n+1)) (t : K) (v : Fin (n+1) → K) :
    r.eval t v = r.coeff 0 * v 0 + (tailRow r).eval t (fun i => v i.succ) := by
  simp only [Row.eval, tailRow, Fin.sum_univ_succ]
  ring

private def project {I : Type*} {n : ℕ} (r : I → Row K (n+1)) : I ⊕ (I × I) → Row K n
  | .inl i => if (r i).coeff 0 = 0 then tailRow (r i) else zrow _
  | .inr (i,j) => if (r i).coeff 0 < 0 ∧ 0 < (r j).coeff 0 then
      combine (-(r i).coeff 0)⁻¹ ((r j).coeff 0)⁻¹ (tailRow (r i)) (tailRow (r j))
    else zrow _

private theorem project_iff {I : Type*} [Fintype I] {n : ℕ} (r : I → Row K (n+1)) (t : K) :
    imp r t ↔ imp (project r) t := by
  classical
  let a := fun i => (r i).coeff 0
  let B := fun (v : Fin n → K) i => (tailRow (r i)).eval t v
  have iffV (v : Fin n → K) : (∃ y, ∀ i, a i*y + B v i ≤ 0) ↔
      ∀ j, (project r j).eval t v ≤ 0 := by
    rw [interval_project]
    constructor
    · rintro ⟨hf, hp⟩ (i|⟨i,j⟩)
      · by_cases h : (r i).coeff 0 = 0
        · simpa [project,h,B] using hf i h
        · simp [project,h,zrow,Row.eval]
      · by_cases h : (r i).coeff 0 < 0 ∧ 0 < (r j).coeff 0
        · rw [project,if_pos h,eval_combine]
          have H := hp i j h.1 h.2
          change B v i / (-a i) ≤ (-B v j)/(a j) at H
          rw [neg_div] at H
          change (-a i)⁻¹ * B v i + (a j)⁻¹ * B v j ≤ 0
          rw [mul_comm ((-a i)⁻¹),mul_comm ((a j)⁻¹),←div_eq_mul_inv,←div_eq_mul_inv]
          linarith
        · simp [project,h,zrow,Row.eval]
    · intro h
      refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
      · simpa [project,show (r i).coeff 0 = 0 from hi,B] using h (.inl i)
      · have H := h (.inr (i,j))
        rw [project,if_pos (show (r i).coeff 0 < 0 ∧ 0 < (r j).coeff 0 from ⟨hi,hj⟩),eval_combine] at H
        change (-a i)⁻¹ * B v i + (a j)⁻¹ * B v j ≤ 0 at H
        rw [mul_comm ((-a i)⁻¹),mul_comm ((a j)⁻¹),←div_eq_mul_inv,←div_eq_mul_inv] at H
        rw [neg_div]
        linarith
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => v i.succ,(iffV _).1 ⟨v 0,fun i => ?_⟩⟩
    exact (eval_split (r i) t v) ▸ hv i
  · rintro ⟨v,hv⟩
    obtain ⟨y,hy⟩ := (iffV v).2 hv
    refine ⟨Fin.cons y v,fun i => ?_⟩
    rw [eval_split]; simpa [a,B] using hy i

theorem finite_lp_attains {I : Type*} [Fintype I] {n : ℕ} (r : I → Row K n)
    (feasible : ∃ t, imp r t) (bounded : ∃ M, ∀ t, imp r t → t ≤ M) :
    ∃ t, imp r t ∧ ∀ s, imp r s → s ≤ t := by
  induction n generalizing I with
  | zero =>
    have h (t : K) : imp r t ↔ ∀ i, (r i).objective*t+(r i).constant ≤ 0 := by
      constructor
      · rintro ⟨v,hv⟩ i; simpa [Row.eval,add_comm] using hv i
      · intro hv; exact ⟨fun _ => 0,fun i => by simpa [Row.eval,add_comm] using hv i⟩
    obtain ⟨s,hs⟩ := feasible
    obtain ⟨M,hM⟩ := bounded
    obtain ⟨t,ht,hm⟩ := interval_max _ _ ⟨s,(h s).1 hs⟩ ⟨M,fun s hs => hM s ((h s).2 hs)⟩
    exact ⟨t,(h t).2 ht,fun s hs => hm s ((h s).1 hs)⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := feasible
    obtain ⟨M,hM⟩ := bounded
    obtain ⟨t,ht,hm⟩ := ih (project r) ⟨s,(project_iff r s).1 hs⟩
      ⟨M,fun x hx => hM x ((project_iff r x).2 hx)⟩
    exact ⟨t,(project_iff r t).2 ht,fun s hs => hm s ((project_iff r s).1 hs)⟩

/-- A projected inequality is an explicit nonnegative combination of the original rows.
The equality holds at any value of the eliminated first variable. -/
private theorem lift_projected_row {I : Type*} [Fintype I] {n : ℕ}
    (r : I → Row K (n+1)) (j : I ⊕ (I × I)) (t : K) :
    ∃ g : I → K, (∀ i, 0 ≤ g i) ∧ ∀ v : Fin (n+1) → K,
      (∑ i, g i*(r i).eval t v) = (project r j).eval t (fun i => v i.succ) := by
  classical
  rcases j with i|⟨i,j⟩
  · by_cases h : (r i).coeff 0 = 0
    · refine ⟨fun k => if k=i then 1 else 0,fun k => by by_cases h : k=i <;> simp [h],fun v => ?_⟩
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rw [eval_split,project,if_pos h,h,zero_mul,zero_add]
    · exact ⟨0,fun _ => le_rfl,fun v => by simp [project,h,zrow,Row.eval]⟩
  · by_cases h : (r i).coeff 0 < 0 ∧ 0 < (r j).coeff 0
    · let a := (-(r i).coeff 0)⁻¹
      let b := ((r j).coeff 0)⁻¹
      have ha : 0 ≤ a := (inv_pos.mpr (neg_pos.mpr h.1)).le
      have hb : 0 ≤ b := (inv_pos.mpr h.2).le
      refine ⟨fun k => (if k=i then a else 0) + (if k=j then b else 0),?_,?_⟩
      · intro k; apply add_nonneg <;> split <;> first | assumption | exact le_rfl
      · intro v
        simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        rw [project,if_pos h,eval_combine,eval_split (r i),eval_split (r j)]
        have ai : a*((r i).coeff 0) = -1 := by
          dsimp [a]; rw [inv_neg,neg_mul,inv_mul_cancel₀ h.1.ne]
        have bj : b*((r j).coeff 0) = 1 := inv_mul_cancel₀ h.2.ne'
        change a*_+b*_=a*_+b*_
        rw [mul_add,mul_add b,←mul_assoc,←mul_assoc b,ai,bj]
        ring
    · exact ⟨0,fun _ => le_rfl,fun v => by simp [project,h,zrow,Row.eval]⟩

/-- Farkas certificate of infeasibility for a finite system of affine weak inequalities:
a nonnegative combination of the left sides is strictly positive for every input. -/
theorem farkas {I : Type*} [Fintype I] {n : ℕ} (r : I → Row K n) (t : K) :
    ¬ imp r t ↔ ∃ w : I → K, (∀ i, 0 ≤ w i) ∧
      ∀ v : Fin n → K, 0 < ∑ i, w i*(r i).eval t v := by
  classical
  constructor
  · intro no
    induction n generalizing I with
    | zero =>
      have bad : ∃ i, 0 < (r i).eval t 0 := by
        by_contra! none; exact no ⟨0,none⟩
      obtain ⟨i,hi⟩ := bad
      refine ⟨fun k => if k=i then 1 else 0,fun k => by by_cases h : k=i <;> simp [h],fun v => ?_⟩
      simpa [ite_mul,Row.eval] using hi
    | succ n ih =>
      obtain ⟨w,wn,strict⟩ := ih (project r) (fun h => no ((project_iff r t).2 h))
      choose g gn lift using fun j => lift_projected_row r j t
      refine ⟨fun i => ∑ j, w j*g j i,fun i => Finset.sum_nonneg
        (fun j _ => mul_nonneg (wn j) (gn j i)),fun v => ?_⟩
      have key : (∑ i, (∑ j, w j*g j i)*(r i).eval t v) =
          ∑ j, w j*(project r j).eval t (fun l => v l.succ) := by
        simp only [Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [←Finset.mul_sum,lift j v]
      rw [key]; exact strict _
  · rintro ⟨w,wn,strict⟩ ⟨v,hv⟩
    have hn : (∑ i, w i*(r i).eval t v) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (wn i) (hv i))
    exact (not_le_of_gt (strict v)) hn

#print axioms farkas

#print axioms finite_lp_attains
end Polyhedron
end Overnight
