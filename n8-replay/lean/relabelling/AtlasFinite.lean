import AtlasActions

/-! Native table checks and semantic relabeling for the exact serializer indices
of the orbit atlas. No external permutation identification is assumed. -/
namespace N8Audit.PartitionRelabel
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

theorem atlas_dimensions : markRows.size = 40320 ∧ OrbitHints.action.size = 40320*119 := by
  native_decide

theorem atlas_marks : ∀ r : AtlasIndex, ∀ x : Mark,
    invMark r (idxMark r x) = x ∧ idxMark r (invMark r x) = x ∧
      (idxMark r x).val = (markRows[r.val]!)[x.val]! := by native_decide

def atlasMark (r : AtlasIndex) : Equiv.Perm Mark :=
  ⟨idxMark r,invMark r,fun x => (atlas_marks r x).1,fun x => (atlas_marks r x).2.1⟩

theorem atlas_labels : ∀ r : AtlasIndex, ∀ d : Label,
    (idxLabel r d).val = OrbitHints.act OrbitHints.action r.val d.val := by native_decide

theorem atlas_root : ∀ r : AtlasIndex, ∀ d : Label, ∀ x : Mark,
    goodReference r d x = true := by native_decide


#print axioms atlas_root
end N8Audit.PartitionRelabel
