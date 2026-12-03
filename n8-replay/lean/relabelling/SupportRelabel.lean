import PartitionRelabel

/-! Marking permutations preserve the existence of real effective designs on a
cell. This transport permits an archived representative to discharge the full
labelled orbit of that cell. -/
namespace N8Audit.PartitionRelabel
open scoped BigOperators

def inverse {σ : Equiv.Perm Mark} (L : Relabel σ) : Relabel σ.symm where
  labels := L.labels.symm
  pairs := fun t => (L.pairs (σ.symm t)).symm
  sep_eq := fun d x y => by simpa using (L.sep_eq (L.labels.symm d) (σ.symm x) (σ.symm y)).symm
  hits_eq := fun d t p => by
    simpa using (L.hits_eq (L.labels.symm d) (σ.symm t) ((L.pairs (σ.symm t)).symm p)).symm

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def push {σ : Equiv.Perm Mark} (L : Relabel σ) (a : Label → R) : Label → R :=
  fun d => a (L.labels.symm d)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem push_mass {σ : Equiv.Perm Mark} (L : Relabel σ) (a : Label → R) (t : Mark) (p : PairAtMark) :
    mass (push L a) (σ t) (L.pairs t p) = mass a t p := by
  unfold mass
  rw [← Equiv.sum_comp L.labels (fun d : Label => push L a d * (N d.val (σ t).val (L.pairs t p).val : R))]
  apply Finset.sum_congr rfl
  intro d _
  simp only [push,Equiv.symm_apply_apply,N,L.hits_eq]

omit [IsStrictOrderedRing R] in
theorem push_effective {σ : Equiv.Perm Mark} (L : Relabel σ) (a : Label → R)
    (ha : effective a) : effective (push L a) := by
  refine ⟨?_, fun d => ha.2.1 (L.labels.symm d), ?_⟩
  · intro t p
    obtain ⟨r,rfl⟩ := σ.surjective t
    have transfer (q : PairAtMark) :
        mass (push L a) (σ r) q = mass a r ((L.pairs r).symm q) := by
      simpa using push_mass L a r ((L.pairs r).symm q)
    rw [transfer, transfer]
    exact (ha.1 r _).trans (ha.1 r _).symm
  · obtain ⟨d,hd⟩ := ha.2.2
    exact ⟨L.labels d,by simpa [push] using hd⟩

theorem supports_transfer {σ : Equiv.Perm Mark} (L : Relabel σ) {C D : Finset Label}
    (maps : ∀ d ∈ C, L.labels d ∈ D) (h : supports C R) : supports D R := by
  obtain ⟨a,ha,sub⟩ := h
  refine ⟨push L a, push_effective L a ha, ?_⟩
  intro d hd
  have hd' : 0 < push L a d := N8Audit.support_iff.mp hd
  have mem := sub (N8Audit.support_iff.mpr (show 0 < a (L.labels.symm d) from hd'))
  simpa using maps _ mem

theorem supports_map_iff {σ : Equiv.Perm Mark} (L : Relabel σ) (C : Finset Label) :
    supports (C.map L.labels.toEmbedding) R ↔ supports C R := by
  constructor
  · exact supports_transfer (inverse L) (fun _ h => Finset.mem_map_equiv.mp h)
  · exact supports_transfer L (fun d h => Finset.mem_map.mpr ⟨d,h,rfl⟩)

#print axioms supports_map_iff
end N8Audit.PartitionRelabel
