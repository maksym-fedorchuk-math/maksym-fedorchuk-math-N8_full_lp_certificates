import CriticalArchive
import CurveRelabel
import ArchivedOrbit
import N8Conclusion

/-! Construct the mathematical run directly from level membership, archived
critical cells, and parent death times. Only the three finite, labelled table
conditions in CheckedMasks remain to be supplied by the disk replay. -/
namespace Overnight.TraceAssembly
open N8Audit N8Audit.PartitionRelabel N8Geometry
abbrev Cell := Finset Label

def orbit (C T : Cell) := ∃ σ : Equiv.Perm Mark, ∃ L : FRelabel σ,
  T = C.map L.labels.toEmbedding

def published (k : Nat) (C : Cell) : Prop :=
  (k=0 ∧ C=∅) ∨ (0<k ∧ k<13 ∧ C.card=k ∧ ∃ H, inArchivedFrontier H ∧ orbit H C)

def rejected (C : Cell) : Prop := ∃ w ∈ CriticalArchive.witnesses, orbit (asCell w.cell) C

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem rejected_sound {C : Cell} (h : rejected C) :
    isCritical (Cone.generated (matrix R)) C := by
  obtain ⟨w,hw,σ,L,rfl⟩ := h
  apply (critical_iff R _).1
  exact (critical_map_iff L (asCell w.cell)).2 (CriticalArchive.all_archived_critical R w hw)

theorem published_rep {k : Nat} {C : Cell} (hk : 0 < k) (h : published k C) :
    represented R C := by
  rcases h with ⟨rfl,_⟩ | ⟨_,_,_,H,hH,σ,L,he⟩
  · omega
  · exact represented_of_relabelling L.toRelabel hH he

def covered (k : Nat) (T : Cell) :=
  T.card = k+1 ∧ (∀ i ∈ T, published k (T.erase i)) ∧ ¬rejected T

structure Masks where
  waves : Nat → Nat
  dead : Nat → Nat → Cell → Prop
  extra : Nat → Cell → Cell

def active (m : Masks) (k w : Nat) (T : Cell) :=
  covered k T ∧ ∀ i ∈ T, ∀ u < w, ¬m.dead k u (T.erase i)

/-- The first two fields can be checked at representative parents by equivariance.
The first inclusion suffices, although the executable checks both inclusions. -/
structure CheckedMasks (m : Masks) : Prop where
  atDeath : ∀ k < 13, ∀ w < m.waves k, ∀ C, m.dead k w C →
    ∀ d ∉ C, active m k w (insert d C) → d ∈ m.extra k C
  atFinish : ∀ k < 13, ∀ T, active m k (m.waves k) T → published (k+1) T
  separates : ∀ k < 13, ∀ w < m.waves k, ∀ C, m.dead k w C →
    sepOn C (C ∪ m.extra k C)

theorem sep_mono {C U V : Cell} (sub : U ⊆ V) (sep : sepOn C V) : sepOn C U := by
  rcases sep with ⟨t,z,hz,hp,hs⟩
  exact ⟨t,z,hz,fun d hd => hp d (sub hd),hs⟩

def assemble (m : Masks) (h : CheckedMasks m) : Run (Cone.generated (matrix R)) where
  level := published
  active := active m
  dead := m.dead
  waves := m.waves
  seed := Or.inl ⟨rfl,rfl⟩
  first := by
    intro k _ T hs faces hn
    exact ⟨⟨hs,faces,fun hcrit => hn (rejected_sound R hcrit)⟩,
      fun _ _ _ hup => (Nat.not_lt_zero _ hup).elim⟩
  lost := by
    classical
    intro k _ w _ T _ alive removed
    by_contra! hn
    apply removed
    refine ⟨alive.1,?_⟩
    intro i hi u hu
    by_cases hlt : u < w
    · exact alive.2 i hi u hlt
    · have he : u=w := by omega
      exact he.symm ▸ hn i hi
  sep := by
    classical
    intro k hk w hw C dead
    apply sep_mono _ (h.separates k hk w hw C dead)
    intro d hd
    rcases Finset.mem_union.mp hd with hC | he
    · exact Finset.mem_union_left _ hC
    · obtain ⟨_,hnot,child⟩ := Finset.mem_filter.mp he
      exact Finset.mem_union_right _ (h.atDeath k hk w hw C dead d hnot child)
  publish := h.atFinish
  finished := by
    intro T hp
    rcases hp with ⟨h,_⟩ | ⟨_,h,_⟩ <;> omega

theorem containment_from_archive_masks (m : Masks) (h : CheckedMasks m) (a : Label → R)
    (balance : balanced a) (nonnegative : ∀ d, 0 ≤ a d) :
    ∃ w : Curve → R, (∀ j, 0 ≤ w j) ∧ ∀ i, (∑ j, matrix R i j*w j) = a i :=
  eight_marking_inclusion R (assemble R m h) (fun _ hpos _ => published_rep R hpos)
    a balance nonnegative

#print axioms assemble
#print axioms containment_from_archive_masks
end Overnight.TraceAssembly
