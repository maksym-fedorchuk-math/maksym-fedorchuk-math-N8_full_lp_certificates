import DeadSemantics
import AnchorRelabel

namespace N8Audit.DeadArchive
open PartitionRelabel

/-- Transport a canonical parent, weakening the target upper set whenever the
recorded mask contains every active extension. -/
theorem transfer_separator {C U V : Finset Label} {σ : Equiv.Perm Mark} (L : Relabel σ)
    (h : sepOn C U) (sub : V ⊆ U.map L.labels.toEmbedding) :
    sepOn (C.map L.labels.toEmbedding) V :=
  sepOn_transport L (fun d hd => Finset.mem_map.mpr ⟨d,hd,rfl⟩)
    (fun _ he => Finset.mem_map_equiv.mp (sub he)) h

#print axioms transfer_separator
end N8Audit.DeadArchive
