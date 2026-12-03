import AtlasTransfer
import AnchorRelabel

/-! Every marking permutation has a transporter index, and membership can be
stated entirely using the raw bytes read by the replay. -/
namespace N8Audit.PartitionRelabel

theorem perms_contain {xs available : List Nat} (hn : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ available) : xs ∈ OrbitHints.perms xs.length available := by
  induction xs generalizing available with
  | nil => simp [OrbitHints.perms]
  | cons x xs ih =>
    have h := List.nodup_cons.mp hn
    apply List.mem_flatMap.mpr
    refine ⟨x,sub x (by simp),List.mem_map.mpr ⟨xs,ih h.2 ?_,rfl⟩⟩
    intro y hy
    have ne : y ≠ x := by rintro rfl; exact h.1 hy
    exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem _ hy))

theorem atlas_exhaustive (σ : Equiv.Perm Mark) : ∃ r : AtlasIndex, atlasMark r = σ := by
  let word := List.ofFn (fun i : Mark => (σ i).val)
  have hn : word.Nodup := List.nodup_ofFn.mpr (fun _ _ h => σ.injective (Fin.ext h))
  have hs : ∀ x ∈ word, x ∈ List.range 8 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact List.mem_range.mpr (σ i).isLt
  have hw : word ∈ OrbitHints.perms 8 (List.range 8) := by
    simpa only [word,List.length_ofFn] using perms_contain hn hs
  have hr : word.toArray ∈ markRows := by
    apply Array.mem_toArray.mpr
    exact List.mem_map.mpr ⟨word,hw,rfl⟩
  obtain ⟨i,hi,he⟩ := Array.getElem_of_mem hr
  let r : AtlasIndex := ⟨i,atlas_dimensions.1 ▸ hi⟩
  refine ⟨r,Equiv.ext fun k => Fin.ext ?_⟩
  calc (idxMark r k).val = (markRows[i]!)[k.val]! := (atlas_marks r k).2.2
    _ = word.toArray[k.val]! := by rw [getElem!_pos markRows i hi,he]
    _ = (σ k).val := by
      rw [getElem!_pos word.toArray k.val (by simp only [List.size_toArray,word,List.length_ofFn]; exact k.isLt),List.getElem_toArray]
      simp only [word,List.getElem_ofFn]

/-- Equality of target cell membership with the partition IDs in the actual
numeric transporter row, before wrapping raw naturals in Fin 119. -/
def sendsAtlas (r : AtlasIndex) (C D : Finset Label) : Prop :=
  ∀ n : Nat, (∃ e ∈ D, e.val = n) ↔
    ∃ d ∈ C, OrbitHints.act OrbitHints.action r.val d.val = n

theorem atlas_sends_iff (r : AtlasIndex) (C D : Finset Label) :
    sendsAtlas r C D ↔ D = atlasCell r C := by
  constructor
  · intro h
    ext e
    constructor
    · intro em
      obtain ⟨d,dm,eq⟩ := (h e.val).1 ⟨e,em,rfl⟩
      exact Finset.mem_image.mpr ⟨d,dm,Fin.ext ((atlas_labels r d).trans eq)⟩
    · intro em
      obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp em
      obtain ⟨z,zm,ze⟩ := (h (idxLabel r d).val).2 ⟨d,dm,(atlas_labels r d).symm⟩
      exact (Fin.ext ze : z = idxLabel r d) ▸ zm
  · rintro rfl n
    constructor
    · rintro ⟨_,he,rfl⟩
      obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp he
      exact ⟨d,dm,(atlas_labels r d).symm⟩
    · rintro ⟨d,dm,rfl⟩
      exact ⟨idxLabel r d,Finset.mem_image.mpr ⟨d,dm,rfl⟩,atlas_labels r d⟩

/-- A row certificate can list only the forward images. Equality of cell
cardinalities and injectivity of the marking action give the reverse inclusion. -/
theorem sendsAtlas_of_images (r : AtlasIndex) {C D : Finset Label} (size : C.card = D.card)
    (images : ∀ d ∈ C, ∃ e ∈ D, OrbitHints.act OrbitHints.action r.val d.val = e.val) :
    sendsAtlas r C D := by
  obtain ⟨L⟩ := exists_relabel (atlasMark r)
  have sub : atlasCell r C ⊆ D := by
    intro x hx
    obtain ⟨d,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e,em,he⟩ := images d hm
    have eq : idxLabel r d = e := Fin.ext ((atlas_labels r d).trans he)
    exact eq.symm ▸ em
  have cards : (atlasCell r C).card = D.card := by
    rw [atlasCell_map r L,Finset.card_map,size]
  exact (atlas_sends_iff r C D).mpr (Finset.eq_of_subset_of_card_le sub cards.symm.le).symm

theorem raw_orbit_iff (C D : Finset Label) :
    (∃ r : AtlasIndex, sendsAtlas r C D) ↔
    ∃ σ : Equiv.Perm Mark, ∃ L : FRelabel σ, D = C.map L.labels.toEmbedding := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨L⟩ := exists_Frelabel (atlasMark r)
    exact ⟨atlasMark r,L,((atlas_sends_iff r C D).mp hr).trans (atlasCell_map r L.toRelabel C)⟩
  · rintro ⟨σ,L,rfl⟩
    obtain ⟨r,hr⟩ := atlas_exhaustive σ
    subst σ
    exact ⟨r,(atlas_sends_iff r _ _).mpr (atlasCell_map r L.toRelabel C).symm⟩

theorem raw_atlas_anchor (r : AtlasIndex) {C U D V : Finset Label}
    (parent : sendsAtlas r C D) (available : sendsAtlas r U V) :
    sepOn D V ↔ sepOn C U := by
  obtain ⟨L⟩ := exists_relabel (atlasMark r)
  rw [(atlas_sends_iff r C D).mp parent,(atlas_sends_iff r U V).mp available,
    atlasCell_map r L,atlasCell_map r L]
  exact sepOn_map_iff L C U

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem represented_of_raw_atlas (r : AtlasIndex) {C D : Finset Label}
    (mem : inArchivedFrontier D) (maps : sendsAtlas r D C) : represented R C :=
  atlas_represented r mem ((atlas_sends_iff r D C).mp maps)

theorem raw_atlas_design_and_critical (r : AtlasIndex) {C D : Finset Label}
    (maps : sendsAtlas r C D) :
    (supports D R ↔ supports C R) ∧
    (Overnight.Cone.critical (Overnight.N8Geometry.matrix R) D ↔
      Overnight.Cone.critical (Overnight.N8Geometry.matrix R) C) := by
  rw [(atlas_sends_iff r C D).mp maps]
  exact ⟨atlas_support r C,atlas_critical r C⟩

#print axioms raw_orbit_iff
#print axioms raw_atlas_anchor
#print axioms atlas_exhaustive
#print axioms represented_of_raw_atlas
#print axioms raw_atlas_design_and_critical
end N8Audit.PartitionRelabel
