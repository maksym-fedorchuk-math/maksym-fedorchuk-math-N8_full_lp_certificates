import ArchivedOrbit

/-! Transport the actual integer separating vector along permutations of the
distinguished marking, the 21 unordered pairs there, and the boundary labels. -/
namespace N8Audit.PartitionRelabel
open scoped BigOperators

def pushPairs {σ} (L : Relabel σ) (t : Mark) (z : PairAtMark → ℤ) (p : PairAtMark) : ℤ :=
  z ((L.pairs t).symm p)

theorem pair_sum_invariant {σ} (L : Relabel σ) (t : Mark) (z : PairAtMark → ℤ) :
    ∑ p, pushPairs L t z p = ∑ p, z p := by
  exact Equiv.sum_comp (L.pairs t).symm z

theorem score_invariant {σ} (L : Relabel σ) (t : Mark) (z : PairAtMark → ℤ) (d : Label) :
    score (pushPairs L t z) (L.labels d).val (σ t).val = score z d.val t.val := by
  unfold score
  rw [← Equiv.sum_comp (L.pairs t)
    (fun p : PairAtMark => N (L.labels d).val (σ t).val p.val * pushPairs L t z p)]
  apply Finset.sum_congr rfl
  intro p _
  simp [pushPairs,N,L.hits_eq]

theorem sepOn_transport {σ} (L : Relabel σ) {C U D V : Finset Label}
    (parent : ∀ d ∈ C, L.labels d ∈ D)
    (available : ∀ v ∈ V, L.labels.symm v ∈ U) (s : sepOn C U) : sepOn D V := by
  obtain ⟨t,z,hz,nn,d,dm,pos⟩ := s
  refine ⟨σ t,pushPairs L t z,(pair_sum_invariant L t z).trans hz,?_,
    L.labels d,parent d dm,(score_invariant L t z d).symm ▸ pos⟩
  intro e em
  obtain ⟨u,rfl⟩ := L.labels.surjective e
  rw [score_invariant]
  exact nn u (by simpa using available _ em)

theorem sepOn_map_iff {σ} (L : Relabel σ) (C U : Finset Label) :
    sepOn (C.map L.labels.toEmbedding) (U.map L.labels.toEmbedding) ↔ sepOn C U := by
  constructor
  · apply sepOn_transport (inverse L) (fun _ hm => Finset.mem_map_equiv.mp hm)
    exact fun v hv => Finset.mem_map.mpr ⟨v,hv,rfl⟩
  · apply sepOn_transport L (fun d h => Finset.mem_map.mpr ⟨d,h,rfl⟩)
    exact fun _ h => Finset.mem_map_equiv.mp h

#print axioms sepOn_map_iff
end N8Audit.PartitionRelabel
