import SupportRelabel
import RealWaves

namespace N8Audit
open PartitionRelabel
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- If an archived representative maps to the labelled cell, it witnesses the
semantic representative predicate in the exhaustion proof. -/
theorem represented_of_relabelling {σ} (L : Relabel σ) {C C₀ : Finset Label}
    (mem : inArchivedFrontier C₀) (relabel : C = C₀.map L.labels.toEmbedding) :
    represented R C := by
  refine ⟨C₀,mem,?_⟩
  rw [relabel]
  exact (supports_map_iff L C₀).1

/-- The same implication with the archived map oriented the other way. -/
theorem represented_of_relabelling_to {σ} (L : Relabel σ) {C C₀ : Finset Label}
    (mem : inArchivedFrontier C₀) (relabel : C₀ = C.map L.labels.toEmbedding) :
    represented R C := by
  refine ⟨C₀,mem,?_⟩
  rw [relabel]
  exact (supports_map_iff L C).2

#print axioms represented_of_relabelling
end N8Audit
