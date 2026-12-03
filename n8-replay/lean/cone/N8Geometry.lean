import ExtremeRay
import FrontierSemantics
import Mathlib.Tactic.NormNum

/-! The literal boundary and F-curve matrices at eight markings. Checked integer identities
are transferred to each ordered field. The four-partition indices are those of the original
job, and their set is checked against independent exhaustive generation. -/
namespace Overnight.N8Geometry
open N8Audit
open Lean

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

abbrev Curve := Fin 1701
abbrev Equation := Mark × PairAtMark

def parts : Array (List Nat) := Id.run do
  let .ok j := Json.parse (include_str "N8Curves.json") | return #[]
  let .ok d := (fromJson? j : Except String (Array (List Nat))) | return #[]
  return d

def partitions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (partitions n).flatMap fun p =>
    ((List.range p.length).map fun j => p.modify j (· + 2^n)) ++
    (if p.length < 4 then [p ++ [2^n]] else [])

def partitionKey (r : List Nat) := r.mergeSort.foldl (fun a b => a*256+b) 0

def rootSide (m : Nat) := if m < 128 then m else 255-m
def sideMask (l : List Nat) := l.foldl (fun m i => m ||| 2^i) 0

def sideIndices : Array Nat := Id.run do
  let mut ix := Array.replicate 128 119
  for (l,i) in sideList.toList.zipIdx do ix := ix.set! (sideMask l) i
  return ix

/-- The proper boundaries indexed by the three 2+2 unions intersect with +1.
A nonsingleton branch has intersection -1. -/
def fRow (p : List Nat) : Array Int := Id.run do
  let mut r := Array.replicate 119 (0 : Int)
  let [a,b,c,e] := p | return r
  for z in [a ||| b,a ||| c,a ||| e] do
    let i := sideIndices[rootSide z]!
    r := r.modify i (·+1)
  for z in [a,b,c,e] do
    let i := sideIndices[rootSide z]!
    if i<119 then r := r.modify i (·-1)
  return r

def fRows := parts.map fRow

def matrixZ (i : Label) (j : Curve) : ℤ := (fRows[j.val]!)[i.val]!

def qNumerators : Array Int := sideList.map fun s => ((s.length * (8-s.length) : Nat) : Int)-7
def qZ (i : Label) : ℤ := qNumerators[i.val]!

def equationRows : Array (Array Int) := Id.run do
  let mut rows := #[]
  for t in [:8] do
    for p in [:21] do
      rows := rows.push ((Array.range 119).map (fun d => N d t p - N d t 0))
  return rows

def equationZ (h : Equation) (d : Label) : ℤ :=
  (equationRows[h.1.val*21+h.2.val]!)[d.val]!

theorem order_exhausts : parts.size = 1701 ∧
    ((parts.toList.map partitionKey).mergeSort =
      (((partitions 8).filter (fun p => p.length == 4)).map partitionKey).mergeSort) := by
  native_decide

theorem equation_formula : ∀ (h : Equation) (d : Label),
    equationZ h d = N d.val h.1.val h.2.val - N d.val h.1.val 0 := by native_decide

theorem q_nonnegative_Z : ∀ i : Label, 0 ≤ qZ i := by native_decide
theorem q_on_columns_Z : ∀ j : Curve, (∑ i : Label, qZ i * matrixZ i j) = 7 := by native_decide
theorem balance_on_columns_Z : ∀ (h : Equation) (j : Curve),
    (∑ i : Label, equationZ h i * matrixZ i j) = 0 := by native_decide

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def matrix (i : Label) (j : Curve) : R := (matrixZ i j : R)
def q (i : Label) : R := (qZ i : R)/7
def equation (h : Equation) (d : Label) : R := (equationZ h d : R)

theorem q_nonnegative : Cone.positiveOrthant (q R) := by
  intro i; exact div_nonneg (Int.cast_nonneg.mpr (q_nonnegative_Z i)) (by norm_num)

theorem q_on_columns (j : Curve) : (∑ i, q R i * matrix R i j)=1 := by
  have h := congrArg (fun v : ℤ => (v : R)) (q_on_columns_Z j)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_ofNat] at h
  calc
    (∑ i, q R i * matrix R i j) = (∑ i, (qZ i : R) * (matrixZ i j : R)) * 7⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [q,matrix,div_eq_mul_inv]; ring
    _ = 1 := by rw [h]; norm_num

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem balance_on_columns (h : Equation) (j : Curve) :
    (∑ i, equation R h i * matrix R i j)=0 := by
  have v := congrArg (fun z : ℤ => (z : R)) (balance_on_columns_Z h j)
  simpa only [equation,matrix,Int.cast_sum,Int.cast_mul,Int.cast_zero] using v

set_option linter.unusedSectionVars false in
theorem balance_iff (a : Label → R) : Cone.balanced (equation R) a ↔ N8Audit.balanced a := by
  have ident (h : Equation) : Cone.dot (equation R h) a =
      mass a h.1 h.2 - mass a h.1 0 := by
    simp only [Cone.dot,equation,equation_formula,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,mass]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> exact mul_comm _ _
  constructor
  · intro eqn t p; exact sub_eq_zero.mp ((ident (t,p)).symm.trans (eqn (t,p)))
  · intro bal h; rw [ident,bal h.1 h.2,sub_self]

theorem nonzero_design_iff (a : Label → R) :
    Cone.design (equation R) a ∧ a ≠ 0 ↔ N8Audit.effective a := by
  constructor
  · rintro ⟨⟨nn,bal⟩,nz⟩
    refine ⟨(balance_iff R a).1 bal,nn,?_⟩
    by_contra! h
    exact nz (funext fun i => le_antisymm (h i) (nn i))
  · rintro ⟨bal,nn,d,pos⟩
    refine ⟨⟨nn,(balance_iff R a).2 bal⟩,?_⟩
    intro eq; rw [eq] at pos; simp at pos

/-- The literal matrix now supplies every hypothesis of the cone reduction except
the proposition about criticality of supports being decided by the search. -/
theorem contains_of_critical (c :
    ∀ a : Label → R, effective a → Cone.critical (matrix R) (N8Audit.support a)) :
    ∀ x : Label → R, Cone.design (equation R) x → Cone.generated (matrix R) x := by
  apply Cone.containment_of_supports _ _ _ (q_nonnegative R) (q_on_columns R) (balance_on_columns R)
  intro a h nz; exact c a ((nonzero_design_iff R a).1 ⟨h,nz⟩)

#print axioms order_exhausts
#print axioms contains_of_critical
end Overnight.N8Geometry
