import FiniteOpt
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Real (in fact ordered-field) cone reduction of Section 6.2. The proof uses a bounded
primal linear program to produce a noncritical design from any counterexample. A
minimal-support subdesign then supplies the extremal ray. -/
namespace Overnight
namespace Cone

variable {K I H : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype I] {m : ℕ}

def positiveOrthant {J : Type*} (x : J → K) : Prop := ∀ j, 0 ≤ x j

def combination (A : I → Fin m → K) (w : Fin m → K) : I → K :=
  fun i => ∑ j, A i j*w j

def generated (A : I → Fin m → K) (x : I → K) : Prop :=
  ∃ w, positiveOrthant w ∧ combination A w = x

def dot (c x : I → K) : K := ∑ i, c i * x i

def balanced (L : H → I → K) (x : I → K) : Prop := ∀ j, dot (L j) x = 0

def design (L : H → I → K) (x : I → K) : Prop := positiveOrthant x ∧ balanced L x

noncomputable def support (x : I → K) : Finset I := Finset.univ.filter (fun i => 0 < x i)

omit [IsStrictOrderedRing K] in
@[simp] theorem mem_support {x : I → K} {i : I} : i ∈ support x ↔ 0 < x i := by
  simp [support]

def critical (A : I → Fin m → K) (J : Finset I) : Prop :=
  ∃ w, positiveOrthant w ∧ combination A w ≠ 0 ∧ ∀ i, i ∉ J → combination A w i ≤ 0

omit [IsStrictOrderedRing K] [Fintype I] in
theorem critical_mono (A : I → Fin m → K) {S T : Finset I} (sub : S ⊆ T) :
    critical A S → critical A T := by
  rintro ⟨w,hw,hn,h⟩
  exact ⟨w,hw,hn,fun i hi => h i (fun hm => hi (sub hm))⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_combination (c : I → K) (A : I → Fin m → K) (w : Fin m → K) :
    dot c (combination A w) = ∑ j, (∑ i, c i * A i j) * w j := by
  simp only [dot,combination,Finset.mul_sum,Finset.sum_mul,←mul_assoc]
  rw [Finset.sum_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_sub_smul (c x v : I → K) (e : K) :
    dot c (fun i => x i-e*v i) = dot c x-e*dot c v := by
  simp only [dot,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros; ring

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] in
theorem combination_add_smul (A : I → Fin m → K) (w z : Fin m → K) (e : K) (i : I) :
    combination A (fun j => w j+e*z j) i = combination A w i + e*combination A z i := by
  simp only [combination,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros; ring

/-- A uniform step works in every coordinate, including the case of no positive entries in v. -/
theorem small_step {x v : I → K} (hx : positiveOrthant x)
    (off : ∀ i, i ∉ support x → v i ≤ 0) :
    ∃ e : K, 0 < e ∧ ∀ i, e * v i ≤ x i := by
  classical
  let pos := Finset.univ.filter (fun i => 0 < v i)
  by_cases h : pos.Nonempty
  · obtain ⟨m,hm,best⟩ := pos.exists_min_image (fun i => x i/v i) h
    have hm' := (Finset.mem_filter.mp hm).2
    have xm : 0 < x m := by
      by_contra hxm
      exact (not_le_of_gt hm') (off _ (fun hi => hxm (mem_support.mp hi)))
    refine ⟨x m/v m,div_pos xm hm',fun i => ?_⟩
    by_cases hp : 0 < v i
    · exact (le_div_iff₀ hp).mp (best i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_pos xm hm').le (le_of_not_gt hp)).trans (hx i)
  · refine ⟨1,one_pos,fun i => ?_⟩
    have hn : v i ≤ 0 := le_of_not_gt (fun hp => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩)
    simpa using hn.trans (hx i)

/-- Encoding of F-curve coefficients: all coordinate slacks are nonnegative, weights
are nonnegative, and the scalar objective is at most their sum. -/
private def program (A : I → Fin m → K) (x : I → K) :
    I ⊕ (Fin m ⊕ Unit) → Polyhedron.Row K m
  | .inl i => ⟨-x i,0,A i⟩
  | .inr (.inl j) => ⟨0,0,fun k => if j = k then -1 else 0⟩
  | .inr (.inr ()) => ⟨0,1,fun _ => -1⟩

omit [Fintype I] in
private theorem program_iff (A : I → Fin m → K) (x : I → K) (t : K) :
    Polyhedron.imp (program A x) t ↔
    ∃ w : Fin m → K, positiveOrthant w ∧ (∀ i, combination A w i ≤ x i) ∧ t ≤ ∑ j, w j := by
  classical
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,fun j => ?_,fun i => ?_,?_⟩
    · have h := hw (.inr (.inl j))
      simpa [program,Polyhedron.Row.eval,ite_mul] using h
    · have h := hw (.inl i)
      simp [program,Polyhedron.Row.eval] at h
      change (∑ j, A i j*w j) ≤ x i; linarith
    · have h := hw (.inr (.inr ()))
      simpa [program,Polyhedron.Row.eval,sub_eq_add_neg] using h
  · rintro ⟨w,hn,hc,ht⟩
    refine ⟨w,fun j => ?_⟩
    rcases j with (i|j)
    · have h := hc i
      simp [program,Polyhedron.Row.eval,combination] at h ⊢; linarith
    · rcases j with j|⟨⟩
      · simpa [program,Polyhedron.Row.eval,ite_mul] using hn j
      · simpa [program,Polyhedron.Row.eval,sub_eq_add_neg] using ht

/-- Every counterexample leaves a nonzero noncritical residual design after subtracting
an optimal nonnegative F-curve combination. Input c gives the boundary coefficients of
the common functional q with q(F)=1 for each column. -/
theorem noncritical_residual (A : I → Fin m → K) (L : H → I → K) (c : I → K)
    (cnonneg : positiveOrthant c) (normalize : ∀ j, (∑ i, c i*A i j) = 1)
    (columns : ∀ h j, (∑ i, L h i*A i j) = 0)
    (x : I → K) (hx : design L x) (outside : ¬ generated A x) :
    ∃ a : I → K, design L a ∧ a ≠ 0 ∧ ¬ critical A (support a) := by
  classical
  have feasible : Polyhedron.imp (program A x) 0 := (program_iff A x _).2
    ⟨0,fun _ => le_rfl,fun i => by simpa [combination] using hx.1 i,by simp⟩
  have bounded (t : K) (hs : Polyhedron.imp (program A x) t) : t ≤ dot c x := by
    obtain ⟨w,_,hw,ht⟩ := (program_iff A x t).1 hs
    have eq : dot c (combination A w) = ∑ j, w j := by simp [dot_combination,normalize]
    rw [←eq] at ht
    exact ht.trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hw i) (cnonneg i)))
  obtain ⟨t,ht,hmax⟩ := Polyhedron.finite_lp_attains (program A x) ⟨0,feasible⟩ ⟨_,bounded⟩
  obtain ⟨w,hw,hc,htw⟩ := (program_iff A x t).1 ht
  let a := fun i => x i - combination A w i
  have ha : design L a := by
    refine ⟨fun i => sub_nonneg.mpr (hc i),fun h => ?_⟩
    have h1 := dot_sub_smul (L h) x (combination A w) 1
    simpa [a,dot_combination,columns,hx.2 h] using h1
  have nz : a ≠ 0 := by
    intro hz
    apply outside
    refine ⟨w,hw,funext fun i => ?_⟩
    have hi := congrFun hz i
    change x i-combination A w i=0 at hi
    linarith
  refine ⟨a,ha,nz,?_⟩
  rintro ⟨z,hz,hn,off⟩
  have pz : ∃ j, 0 < z j := by
    by_contra! h
    have zz : z = 0 := funext fun j => le_antisymm (h j) (hz j)
    apply hn
    subst z; funext i; simp [combination]
  obtain ⟨j,hj⟩ := pz
  have zs : 0 < ∑ j, z j := Finset.sum_pos' (fun j _ => hz j) ⟨j,Finset.mem_univ _,hj⟩
  obtain ⟨e,he,step⟩ := small_step ha.1 off
  let u := fun j => w j + e*z j
  have hu : Polyhedron.imp (program A x) (∑ j, u j) := (program_iff A x _).2
    ⟨u,fun j => add_nonneg (hw j) (mul_nonneg he.le (hz j)),fun i => by
      have h := step i
      change e*combination A z i ≤ x i-combination A w i at h
      change combination A (fun j => w j+e*z j) i ≤ x i
      rw [combination_add_smul]; linarith,le_rfl⟩
  have h := hmax _ hu
  change (∑ j, (w j+e*z j)) ≤ t at h
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at h
  linarith [mul_pos he zs]

theorem containment_of_supports (A : I → Fin m → K) (L : H → I → K) (c : I → K)
    (cnonneg : positiveOrthant c) (normalize : ∀ j, (∑ i, c i*A i j) = 1)
    (columns : ∀ h j, (∑ i, L h i*A i j) = 0)
    (cover : ∀ a : I → K, design L a → a ≠ 0 → critical A (support a)) :
    ∀ x : I → K, design L x → generated A x := by
  intro x hx
  by_contra outside
  obtain ⟨a,ha,nz,nc⟩ := noncritical_residual A L c cnonneg normalize columns x hx outside
  exact nc (cover a ha nz)

#print axioms noncritical_residual
#print axioms containment_of_supports
end Cone
end Overnight
