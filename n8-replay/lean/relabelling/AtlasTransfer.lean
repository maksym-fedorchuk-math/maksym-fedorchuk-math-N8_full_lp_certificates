import AtlasFinite
import ArchivedOrbit
import CurveRelabel

namespace N8Audit.PartitionRelabel

theorem sep_by_root (d : Label) (x y t : Mark) :
    separated d x y = (separated d x t != separated d y t) := by
  unfold separated
  cases (masks[d.val]!).testBit x.val <;> cases (masks[d.val]!).testBit y.val <;>
    cases (masks[d.val]!).testBit t.val <;> rfl

theorem atlas_sep (r : AtlasIndex) (d : Label) (x y : Mark) :
    separated (idxLabel r d) (atlasMark r x) (atlasMark r y) = separated d x y := by
  have key (m : Mark) :
      separated (idxLabel r d) (atlasMark r m) (atlasMark r 7) = separated d m 7 :=
    beq_iff_eq.mp (atlas_root r d m)
  rw [sep_by_root _ _ _ (atlasMark r 7),key x,key y,←sep_by_root]

/-- For any geometric lift of the displayed marking permutation, the numerical
row of the orbit chart is its actual action on partition labels. -/
theorem atlas_eq_labels (r : AtlasIndex) (L : Relabel (atlasMark r)) (d : Label) :
    idxLabel r d = L.labels d :=
  label_unique L d _ (atlas_sep r d)

def atlasCell (r : AtlasIndex) (C : Finset Label) : Finset Label :=
  C.image (idxLabel r)

theorem atlasCell_map (r : AtlasIndex) (L : Relabel (atlasMark r)) (C : Finset Label) :
    atlasCell r C = C.map L.labels.toEmbedding := by
  ext x
  simp only [atlasCell,Finset.mem_image,Finset.mem_map,Equiv.coe_toEmbedding,atlas_eq_labels r L]

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem atlas_support (r : AtlasIndex) (C : Finset Label) :
    supports (atlasCell r C) R ↔ supports C R := by
  obtain ⟨L⟩ := exists_relabel (atlasMark r)
  rw [atlasCell_map r L]
  exact supports_map_iff L C

omit [IsStrictOrderedRing R] in
theorem atlas_critical (r : AtlasIndex) (C : Finset Label) :
    Overnight.Cone.critical (Overnight.N8Geometry.matrix R) (atlasCell r C) ↔
    Overnight.Cone.critical (Overnight.N8Geometry.matrix R) C := by
  obtain ⟨L⟩ := exists_Frelabel (atlasMark r)
  rw [atlasCell_map r L.toRelabel]
  exact critical_map_iff L C

theorem atlas_represented (r : AtlasIndex) {C C₀ : Finset Label}
    (mem : inArchivedFrontier C₀) (h : C = atlasCell r C₀) : represented R C :=
  ⟨C₀, mem, h ▸ (atlas_support r C₀).1⟩

theorem atlas_represented_to (r : AtlasIndex) {C C₀ : Finset Label}
    (mem : inArchivedFrontier C₀) (h : C₀ = atlasCell r C) : represented R C :=
  ⟨C₀, mem, h ▸ (atlas_support r C).2⟩

#print axioms atlas_represented
#print axioms atlas_critical
end N8Audit.PartitionRelabel
