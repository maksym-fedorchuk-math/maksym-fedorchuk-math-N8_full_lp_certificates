import N8Geometry
import ArchivedCells
import RealWaves

/-! The actual 3,929 F-curve witnesses from job 3608536 imply geometric
criticality of the corresponding labelled cells over any ordered field. Each
sparse integer intersection pattern is evaluated against N8Geometry.matrixZ.
The dense coefficient vector of the mathematical cone is defined explicitly,
and its 1,701-column product is proved equal to that sparse evaluation. -/
namespace Overnight.CriticalArchive
open Lean N8Audit N8Geometry
open scoped BigOperators

structure Witness where
  cell : List Nat
  kind : String
  weights : List (Nat × Nat)
  deriving FromJson, Inhabited

structure DataFile where
  curves : Array (List Nat)
  stages : List (List Witness)
  deriving FromJson, Inhabited

def data : DataFile :=
  match Json.parse (include_str "critical-witnesses.json") with
  | .ok j => (fromJson? j : Except String DataFile).toOption.getD default
  | .error _ => default

def witnesses := data.stages.flatten

def col (e : Nat × Nat) : Curve := Fin.ofNat' 1701 e.1

/-- Sum of the input multiplicities at an F-curve label; duplicate entries would
add exactly, even though the archived supports have no duplicate indices. -/
def coefficient : List (Nat × Nat) → Curve → Nat
  | [], _ => 0
  | e::es, j => (if j = col e then e.2 else 0) + coefficient es j

/-- Sparse intersection with a fixed proper boundary divisor. -/
def sparseValue : List (Nat × Nat) → Label → Int
  | [], _ => 0
  | e::es, d => matrixZ d (col e) * (e.2 : ℤ) + sparseValue es d

def valid (w : Witness) : Bool :=
  w.kind == "farkas" && w.cell.all (· < 119) &&
  w.weights.all (fun e => e.1 < 1701 && e.2 > 0) &&
  decide (∃ d : Label, sparseValue w.weights d ≠ 0) &&
  decide (∀ d : Label, d.val ∉ w.cell → sparseValue w.weights d ≤ 0)

/-- The raw F-curve enumeration order is the one used by the numerical model.
This checks the original grouping by size and the geometry of every witness. -/
theorem checked :
    data.curves = parts ∧ data.stages.map List.length = [0,0,5,7,12,55,225,733,2839,41,9,1,2] ∧
    witnesses.length = 3929 ∧ witnesses.all valid = true := by native_decide

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem dense_eq_sparse (es : List (Nat × Nat)) (d : Label) :
    Cone.combination (matrix R) (fun j => (coefficient es j : R)) d = (sparseValue es d : R) := by
  induction es with
  | nil => simp [Cone.combination,coefficient,sparseValue]
  | cons e rest ih =>
    simp only [Cone.combination] at ih ⊢
    simp only [coefficient,Nat.cast_add,mul_add,Finset.sum_add_distrib,
               sparseValue,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    rw [ih]
    simp only [Nat.cast_ite,Nat.cast_zero,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
               if_true,matrix]

theorem critical_of_valid (w : Witness) (hv : valid w = true) :
    Cone.critical (matrix R) (asCell w.cell) := by
  simp only [valid,Bool.and_eq_true, decide_eq_true_eq] at hv
  refine ⟨fun j => (coefficient w.weights j : R),fun _ => Nat.cast_nonneg _,?_,?_⟩
  · obtain ⟨d,hd⟩ := hv.1.2
    intro zero
    have dz := congrFun zero d
    rw [dense_eq_sparse] at dz
    change ((sparseValue w.weights d : ℤ) : R) = 0 at dz
    exact hd ((Int.cast_eq_zero).1 dz)
  · intro d outside
    rw [dense_eq_sparse]
    exact Int.cast_nonpos.mpr (hv.2 d (fun hw => outside (mem_asCell.mpr hw)))

/-- The named F-curve combination itself proves criticality of each recorded cell. -/
theorem all_archived_critical (w : Witness) (hw : w ∈ witnesses) :
    Cone.critical (matrix R) (asCell w.cell) :=
  critical_of_valid R w (List.all_eq_true.mp checked.2.2.2 w hw)

/-- Same certificate in the real-weight enumeration interface. -/
theorem all_archived_critical_run (w : Witness) (hw : w ∈ witnesses) :
    isCritical (Cone.generated (matrix R)) (asCell w.cell) := by
  obtain ⟨g,nn,nz,off⟩ := all_archived_critical R w hw
  exact ⟨_,⟨g,nn,rfl⟩,nz,off⟩

#print axioms dense_eq_sparse
#print axioms all_archived_critical
#print axioms all_archived_critical_run
end Overnight.CriticalArchive
