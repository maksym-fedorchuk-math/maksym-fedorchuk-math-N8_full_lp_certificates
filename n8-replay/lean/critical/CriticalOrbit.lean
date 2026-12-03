import CriticalArchive
import CurveRelabel

namespace Overnight.CriticalArchive
open N8Audit N8Geometry PartitionRelabel

/-- A cell contains a marking-relabelled archived critical row. For classifying
a cell of the same cardinality this gives exactly the required critical-orbit
witness. Allowing containment also discharges upward criticality pruning. -/
def containsArchivedCritical (C : Finset Label) : Prop :=
  ∃ (w : Witness), w ∈ witnesses ∧ ∃ (σ : Equiv.Perm Mark) (L : FRelabel σ),
    ∀ d ∈ asCell w.cell, L.labels d ∈ C

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem critical_of_contains {C : Finset Label} (h : containsArchivedCritical C) :
    Cone.critical (matrix R) C := by
  obtain ⟨w,hw,σ,L,maps⟩ := h
  exact critical_transfer L maps (all_archived_critical R w hw)

theorem run_critical_of_contains {C : Finset Label} (h : containsArchivedCritical C) :
    isCritical (Cone.generated (matrix R)) C := by
  obtain ⟨w,nn,nz,off⟩ := critical_of_contains R h
  exact ⟨_,⟨w,nn,rfl⟩,nz,off⟩

#print axioms critical_of_contains
#print axioms run_critical_of_contains
end Overnight.CriticalArchive
