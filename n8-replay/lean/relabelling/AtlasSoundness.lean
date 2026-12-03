import AtlasTransfer

/-! The exact ActionsSound premise of the archived positive-pointer trace. -/
namespace N8Audit.PartitionRelabel

theorem atlas_actions_sound (r : AtlasIndex) : ∃ σ : Equiv.Perm Mark, ∃ L : FRelabel σ,
    ∀ d, idxLabel r d = L.labels d := by
  obtain ⟨L⟩ := exists_Frelabel (atlasMark r)
  exact ⟨atlasMark r,L,atlas_eq_labels r L.toRelabel⟩

#print axioms atlas_actions_sound
end N8Audit.PartitionRelabel
