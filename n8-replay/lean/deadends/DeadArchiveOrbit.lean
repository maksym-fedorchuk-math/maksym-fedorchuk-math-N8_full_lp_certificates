import CertifiedDeadends
import DeadRelabel

namespace N8Audit.DeadArchive
open PartitionRelabel

theorem separates_relabelled {k : Nat} {r : Entry} (h : contains k r)
    {σ : Equiv.Perm Mark} (L : Relabel σ) {V : Finset Label}
    (sub : V ⊆ (parent r ∪ extras r).map L.labels.toEmbedding) :
    sepOn ((parent r).map L.labels.toEmbedding) V :=
  transfer_separator L (every_record_separates h) sub

#print axioms separates_relabelled
end N8Audit.DeadArchive
