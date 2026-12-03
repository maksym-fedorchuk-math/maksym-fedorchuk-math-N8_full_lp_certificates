import KeelMoves
import PrimalEffectivity

/-! The actual 119 partition indices, pair incidence equations and rational
Keel quotient are identified. This upgrades coordinate congruence to literal
equality of divisor classes in the presented space. -/
namespace Overnight.N8Geometry
open N8Audit KeelBalance

def side (d : Label) (i : Mark) : Bool := sideList[d.val]!.contains i.val
def endpoint (t : Mark) (p : PairAtMark) (k : Nat) : Mark :=
  ⟨(((pairLists[t.val]!)[p.val]!)[k]!) % 8, Nat.mod_lt _ (by decide)⟩

theorem goodPair : ∀ (t : Mark) (p : PairAtMark), t ≠ endpoint t p 0 ∧
    t ≠ endpoint t p 1 ∧ endpoint t p 0 ≠ endpoint t p 1 := by native_decide

theorem pairMatching : ∀ (d : Label) (t : Mark) (p : PairAtMark),
    N d.val t.val p.val = (if side d (endpoint t p 0) ≠ side d t ∧
      side d (endpoint t p 1) ≠ side d t then 1 else 0 : ℤ) := by native_decide

theorem rationalHit (d : Label) (t : Mark) (p : PairAtMark) :
    (N d.val t.val p.val : ℚ) = pairIndicator side t (endpoint t p 0) (endpoint t p 1) d := by
  rw [pairMatching]
  simp [pairIndicator,apply_ite]

theorem validRow (h : Equation) (f : Coeff Mark Label ℚ) (c : ℚ) :
    Quot.mk (Relation side) f = Quot.mk _ (boundaryShift f (equation ℚ h) c) := by
  obtain ⟨hi,hj,hij⟩ := goodPair h.1 h.2
  obtain ⟨hu,hv,huv⟩ := goodPair h.1 0
  have matchRow : equation ℚ h = (fun b => pairIndicator side h.1 (endpoint h.1 h.2 0)
      (endpoint h.1 h.2 1) b - pairIndicator side h.1 (endpoint h.1 0 0) (endpoint h.1 0 1) b) := by
    funext d
    rw [equation,equation_formula,Int.cast_sub]
    exact congrArg₂ (· - ·) (rationalHit d h.1 h.2) (rationalHit d h.1 0)
  rw [matchRow]
  exact pairDifference_equiv side f c hi hj hij hu hv huv

abbrev rationalPicardPresentation := Presented (A := ℚ) side

def boundaryClass (d : Label → ℚ) : rationalPicardPresentation :=
  Quot.mk (Relation side) (fun _ => 0, d)

theorem boundaryClass_eq_of_rows (d b : Label → ℚ) (s : Fin (Fintype.card Equation) → ℚ)
    (he : ∀ i, b i = d i + ∑ p, equation ℚ ((Fintype.equivFin Equation).symm p) i*s p) :
    boundaryClass d = boundaryClass b := by
  classical
  let rows := fun p => equation ℚ ((Fintype.equivFin Equation).symm p)
  have allmoves := sum_of_moves side rows (fun p => validRow ((Fintype.equivFin Equation).symm p))
    s Finset.univ ((fun _ => 0), d)
  apply allmoves.trans
  apply congrArg
  apply Prod.ext
  · rfl
  · funext i
    simpa [rows] using (he i).symm

/-- A rational F-nef boundary coefficient vector is equal in the rational
Keel presentation to a nonnegative combination of proper boundary generators. -/
theorem eight_marking_effective_class
    (run : N8Audit.Run (Cone.generated (matrix ℚ)))
    (reps : ∀ C : Finset Label, 0 < C.card → C.card < 13 →
      run.level C.card C → represented ℚ C)
    (d : Label → ℚ) (fnef : ∀ j, 0 ≤ ∑ i, d i*matrix ℚ i j) :
    ∃ b : Label → ℚ, (∀ i, 0 ≤ b i) ∧ boundaryClass d = boundaryClass b := by
  classical
  obtain ⟨b,s,hn,he⟩ := eight_marking_rational_effectivity run reps d fnef
  exact ⟨b,hn,boundaryClass_eq_of_rows d b s he⟩

private def eliminate (f : Coeff Mark Label ℚ) (S : Finset Mark) : Coeff Mark Label ℚ :=
  (fun t => if t ∈ S then 0 else f.1 t,
   fun d => f.2 d + ∑ t ∈ S, pairIndicator side t (endpoint t 0 0) (endpoint t 0 1) d * f.1 t)

private theorem eliminate_equiv (f : Coeff Mark Label ℚ) (S : Finset Mark) :
    Quot.mk (Relation side) f = Quot.mk _ (eliminate f S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply congrArg
    apply Prod.ext <;> funext i <;> simp [eliminate]
  | @insert t S ht ih =>
    obtain ⟨hi,hj,hij⟩ := goodPair t 0
    apply ih.trans
    apply (rootShift_equiv side (eliminate f S) (-f.1 t) hi hj hij).trans
    apply congrArg
    apply Prod.ext
    · funext i
      by_cases h : i=t
      · subst i; simp [rootShift,eliminate,ht]
      · simp [rootShift,eliminate,h]
    · funext d
      simp [rootShift,eliminate,ht,add_comm,add_left_comm]

theorem all_classes_have_boundary_coefficients (D : rationalPicardPresentation) :
    ∃ d, D = boundaryClass d := by
  induction D using Quot.inductionOn with
  | _ f =>
    refine ⟨(eliminate f Finset.univ).2, (eliminate_equiv f Finset.univ).trans ?_⟩
    apply congrArg
    apply Prod.ext
    · funext i
      simp [eliminate]
    · rfl

/-- A cotangent line has degree 1 if its marking is a singleton branch. -/
def psiZ (t : Mark) (j : Curve) : ℤ := if (parts[j.val]!).contains (2^t.val) then 1 else 0

theorem fKeelZ : ∀ (j : Curve) (i k : Mark), i ≠ k →
    (∑ d : Label, if side d i ≠ side d k then matrixZ d j else 0) = psiZ i j+psiZ k j := by
  native_decide

theorem fKeel (j : Curve) : KeelDegrees side (fun d => matrix ℚ d j) (fun t => (psiZ t j : ℚ)) := by
  intro i k h
  have z := congrArg (fun v : ℤ => (v : ℚ)) (fKeelZ j i k h)
  simpa [sep,matrix,Int.cast_sum,apply_ite] using z

def evalF (D : rationalPicardPresentation) (j : Curve) : ℚ := Quot.lift
  (pairing (fun t => (psiZ t j : ℚ)) (fun d => matrix ℚ d j))
  (by
    intro f g rel
    cases rel with
    | step c i k h =>
      rw [pairing_addKeel, fKeel j i k h]
      ring) D

@[simp] theorem evalF_boundary (d : Label → ℚ) (j : Curve) :
    evalF (boundaryClass d) j = ∑ i, d i*matrix ℚ i j := by
  simp [evalF,boundaryClass,pairing]

/-- Any rational class in the Picard presentation that is nonnegative on every
four-partition F-curve is equal there to an effective rational boundary class. -/
theorem rational_strong_F
    (run : N8Audit.Run (Cone.generated (matrix ℚ)))
    (reps : ∀ C : Finset Label, 0 < C.card → C.card < 13 →
      run.level C.card C → represented ℚ C)
    (D : rationalPicardPresentation) (fnef : ∀ j, 0 ≤ evalF D j) :
    ∃ b : Label → ℚ, (∀ i, 0 ≤ b i) ∧ D = boundaryClass b := by
  obtain ⟨d,rfl⟩ := all_classes_have_boundary_coefficients D
  exact eight_marking_effective_class run reps d (fun j => by simpa using fnef j)

#print axioms eight_marking_effective_class
#print axioms rational_strong_F
end Overnight.N8Geometry
