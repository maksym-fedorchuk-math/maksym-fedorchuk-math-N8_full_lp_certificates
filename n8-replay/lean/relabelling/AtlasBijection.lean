import AtlasComplete

/-! The transporter numbering and its inverse in the exact S8 orbit file. -/
namespace N8Audit.PartitionRelabel

/-- Lexicographic Lehmer rank of the ordered eight images. -/
def permutationRank (f : Mark → Mark) : Nat :=
  (List.finRange 8).foldl (fun a i =>
    a * (8-i.val) + ((List.finRange 8).drop (i.val+1)).countP (fun j => (f j).val < (f i).val)) 0

theorem atlas_rank : ∀ r : AtlasIndex, permutationRank (idxMark r) = r.val := by native_decide

theorem atlas_injective : Function.Injective atlasMark := by
  intro a b he
  have e : idxMark a = idxMark b := by
    have h := congrArg (fun p : Equiv.Perm Mark => p.toFun) he
    exact h
  exact Fin.ext ((atlas_rank a).symm.trans ((congrArg permutationRank e).trans (atlas_rank b)))

noncomputable def atlasEquiv : AtlasIndex ≃ Equiv.Perm Mark :=
  Equiv.ofBijective atlasMark ⟨atlas_injective,atlas_exhaustive⟩

theorem atlas_recovers (r : AtlasIndex) : permutationRank (atlasEquiv r) = r.val :=
  atlas_rank r

theorem atlas_inverse_index (σ : Equiv.Perm Mark) :
    (atlasEquiv.symm σ).val = permutationRank σ :=
  (atlas_recovers (atlasEquiv.symm σ)).symm.trans
    (congrArg (fun p : Equiv.Perm Mark => permutationRank p) (atlasEquiv.apply_symm_apply σ))

#print axioms atlas_inverse_index
end N8Audit.PartitionRelabel
