import N8Geometry
import RealWaves
import Alternatives

/-! Assembly for eight markings. The only finite-run premises below pin the orbit-expanded
pruning trace and the association of final levels with the literal frontier data.
The geometry of the 119 × 1701 matrix, frontier design checks, and abstract implication
are supplied by imported theorems. -/
namespace Overnight.N8Geometry
open N8Audit

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

set_option linter.unusedSectionVars false in
theorem critical_iff (C : Finset Label) :
    Cone.critical (matrix R) C ↔ isCritical (Cone.generated (matrix R)) C := by
  constructor
  · rintro ⟨w,nn,hn,off⟩
    exact ⟨_,⟨w,nn,rfl⟩,hn,off⟩
  · rintro ⟨v,⟨w,nn,rfl⟩,hn,off⟩
    exact ⟨w,nn,hn,off⟩

/-- Equality of the actual unordered four-partitions. Sorting the lists compares the
parts directly, independently of the base-256 numeric key used by the replay. -/
theorem exact_unordered_geometry :
    (parts.toList.map (fun p => p.mergeSort)).mergeSort =
    (((partitions 8).filter (fun p => p.length == 4)).map (fun p => p.mergeSort)).mergeSort := by
  native_decide

theorem eight_critical_iff_no_divisor (C : Finset Label) :
    isCritical (Cone.generated (matrix R)) C ↔ ¬ Cone.complementary (matrix R) C :=
  (critical_iff R C).symm.trans (Cone.critical_iff_no_divisor _ C _ (q_on_columns R))

/-- Conditional only on the finite trace of orbit generation/pruning and the labelling
of its frontiers. Both are checked on the archived job by the separate orbit replay. -/
theorem eight_marking_inclusion
    (run : N8Audit.Run (Cone.generated (matrix R)))
    (reps : ∀ C : Finset Label, 0 < C.card → C.card < 13 →
      run.level C.card C → represented R C) (a : Label → R)
    (balanced : N8Audit.balanced a) (nonnegative : ∀ d, 0 ≤ a d) :
    ∃ w : Curve → R, (∀ j, 0 ≤ w j) ∧ ∀ i, (∑ j, matrix R i j * w j) = a i := by
  have critical (v : Label → R) (hv : effective v) :=
    cells_critical_or_empty run reps (J := support v) ⟨v,hv,fun _ h => h⟩
  obtain ⟨w,hw,eq⟩ := contains_of_critical R (fun v hv => (critical_iff R _).2 (critical v hv))
      a ⟨nonnegative,(balance_iff R a).2 balanced⟩
  exact ⟨w,hw,fun i => congrFun eq i⟩

#print axioms eight_marking_inclusion
end Overnight.N8Geometry
