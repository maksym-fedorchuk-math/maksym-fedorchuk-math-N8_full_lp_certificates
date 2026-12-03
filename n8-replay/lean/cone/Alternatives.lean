import Counterexample

/-! The two alternatives in the criticality LP. Primitive nonnegative F-witness and
outside-supported divisor are formulated over an arbitrary ordered field. -/
namespace Overnight
namespace Polyhedron
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem farkas_coordinates {I : Type*} [Fintype I] {n : ℕ} (r : I → Row K n) :
    ¬ imp r 0 ↔ ∃ w : I → K, (∀ i, 0 ≤ w i) ∧
      0 < ∑ i, w i*(r i).constant ∧ ∀ j, (∑ i, w i*(r i).coeff j)=0 := by
  classical
  rw [farkas]
  have key (w : I → K) (x : Fin n → K) :
      (∑ i, w i*(r i).eval 0 x) = (∑ i, w i*(r i).constant)+
      ∑ j, (∑ i, w i*(r i).coeff j)*x j := by
    simp only [Row.eval,mul_zero,add_zero,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,Finset.sum_mul,←mul_assoc]
    rw [Finset.sum_comm (f := fun i j => (w i*(r i).coeff j)*x j)]
  constructor
  · rintro ⟨w,wn,strict⟩
    refine ⟨w,wn,by simpa only [key,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using strict 0,?_⟩
    intro j
    let c := ∑ i, w i*(r i).constant
    let a := ∑ i, w i*(r i).coeff j
    change a=0
    by_contra h
    have s := strict (fun k => if k=j then (-c)/a else 0)
    rw [key] at s
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at s
    change 0 < c + a*((-c)/a) at s
    rw [mul_comm a, div_mul_cancel₀ _ h,add_neg_cancel] at s
    exact lt_irrefl _ s
  · rintro ⟨w,wn,hc,cols⟩
    exact ⟨w,wn,fun v => by simpa [key,cols] using hc⟩

end Polyhedron

namespace Cone
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n m : ℕ}

def complementary (A : Fin n → Fin m → K) (J : Finset (Fin n)) : Prop :=
  ∃ d : Fin n → K, positiveOrthant d ∧ (∀ i ∈ J, d i=0) ∧
    ∀ j, 1 ≤ ∑ i, d i*A i j

private def offMatrix (A : Fin n → Fin m → K) (J : Finset (Fin n)) (i : Fin n) (j : Fin m) : K :=
  if i∈J then 0 else A i j

private def dualRows (A : Fin n → Fin m → K) (J : Finset (Fin n)) :
    Fin n ⊕ Fin m → Polyhedron.Row K n
  | .inl d => ⟨0,0,fun i => if d=i then -1 else 0⟩
  | .inr j => ⟨1,0,fun i => -offMatrix A J i j⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem off_apply (A : Fin n → Fin m → K) (J : Finset (Fin n)) (v : Fin n → K)
    (j : Fin m) : (∑ i, offMatrix A J i j*v i) =
    ∑ i, (if i∈J then 0 else v i)*A i j := by
  apply Finset.sum_congr rfl; intro i _
  by_cases h : i ∈ J <;> simp [offMatrix,h,mul_comm]

private theorem dual_iff (A : Fin n → Fin m → K) (J : Finset (Fin n)) :
    Polyhedron.imp (dualRows A J) 0 ↔ complementary A J := by
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨fun i => if i∈J then 0 else d i,fun i => ?_,fun i hi => if_pos hi,fun j => ?_⟩
    · by_cases h : i ∈ J <;> simp [h]
      have H := hd (.inl i)
      simpa [dualRows,Polyhedron.Row.eval,ite_mul] using H
    · have H := hd (.inr j)
      simp only [dualRows,Polyhedron.Row.eval,mul_zero,add_zero,neg_mul,Finset.sum_neg_distrib] at H
      rw [off_apply] at H
      linarith
  · rintro ⟨d,nn,zero,pos⟩
    refine ⟨d,fun i => ?_⟩
    rcases i with i|j
    · simpa [dualRows,Polyhedron.Row.eval,ite_mul] using nn i
    · simp only [dualRows,Polyhedron.Row.eval,mul_zero,add_zero,neg_mul,Finset.sum_neg_distrib,off_apply]
      have hm (i) : (if i∈J then 0 else d i) = d i := by
        by_cases h : i∈J <;> simp [h,zero]
      simp only [hm]; linarith [pos j]

/-- Gordan's alternative on the columns outside J. A strictly positive dot product
with every generating F-curve can be rescaled to the uniform bound 1. -/
theorem complementary_alternative (A : Fin n → Fin m → K) (J : Finset (Fin n)) :
    ¬ complementary A J ↔ ∃ z : Fin m → K, positiveOrthant z ∧ (0 < ∑ j, z j) ∧
      ∀ i ∉ J, combination A z i ≤ 0 := by
  classical
  rw [←dual_iff,Polyhedron.farkas_coordinates]
  constructor
  · rintro ⟨w,wn,hc,cols⟩
    refine ⟨fun j => w (.inr j),fun j => wn _,?_,fun i hi => ?_⟩
    · simpa [Fintype.sum_sum_type,dualRows] using hc
    · have h := cols i
      simp [Fintype.sum_sum_type,dualRows,offMatrix,hi,mul_ite, mul_comm] at h
      change (∑ j, A i j*w (.inr j)) ≤ 0
      linarith [wn (.inl i)]
  · rintro ⟨z,nn,pos,off⟩
    let w : Fin n ⊕ Fin m → K := Sum.elim (fun i => if i ∈ J then 0 else -combination A z i) z
    refine ⟨w,fun i => ?_,?_,fun i => ?_⟩
    · rcases i with i|j
      · by_cases h : i∈J
        · simp [w,h]
        · simp [w,h,off i h]
      · exact nn j
    · simpa [w,dualRows,Fintype.sum_sum_type] using pos
    · by_cases h : i∈J
      · simp [Fintype.sum_sum_type,dualRows,offMatrix,h,mul_ite,w]
      · simp [Fintype.sum_sum_type,dualRows,offMatrix,h,mul_ite,w,combination,mul_comm]
        rw [Finset.sum_eq_single i]
        · simp [h]
        · intro b _ hbi; simp [hbi]
        · simp

/-- Criticality is equivalent to infeasibility of the outside-supported boundary-divisor
LP, provided a functional takes the same positive value (normalized to one) on each F. -/
theorem critical_iff_no_divisor (A : Fin n → Fin m → K) (J : Finset (Fin n))
    (c : Fin n → K) (normalized : ∀ j, (∑ i, c i*A i j)=1) :
    critical A J ↔ ¬complementary A J := by
  rw [complementary_alternative]
  constructor
  · rintro ⟨z,hn,nonzero,off⟩
    refine ⟨z,hn,?_,off⟩
    have existsPos : ∃ j, 0<z j := by
      by_contra! h
      have eq : z=0 := funext fun j => le_antisymm (h j) (hn j)
      exact nonzero (by subst z; funext i; simp [combination])
    obtain ⟨j,hj⟩ := existsPos
    exact Finset.sum_pos' (fun j _ => hn j) ⟨j,Finset.mem_univ _,hj⟩
  · rintro ⟨z,hn,pos,off⟩
    refine ⟨z,hn,?_,off⟩
    intro zero
    have eq := dot_combination c A z
    rw [zero] at eq
    simp [dot,normalized] at eq
    linarith
#print axioms critical_iff_no_divisor
end Cone
end Overnight
