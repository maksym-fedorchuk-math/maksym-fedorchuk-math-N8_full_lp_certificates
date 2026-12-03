import CurveRelabel
import AtlasActions
import N8Conclusion

/-! One-sided certificate of orbit reachability. Each positive slot gives one pointed
transport to a published row. Rows, slots and deletion charts need not be unique. -/
namespace Overnight.PositiveTrace
open N8Audit N8Audit.PartitionRelabel Overnight.N8Geometry
abbrev Cell := Finset Label

/-- The action used in all pointer and deletion-chart identities. -/
def image (z : AtlasIndex) (C : Cell) : Cell := C.image (idxLabel z)

structure Data (Row : Nat → Type) where
  cell : {k : Nat} → Row k → Cell
  death : {k : Nat} → Row k → Nat
  extra : {k : Nat} → Row k → Cell
  criticalSlot : {k : Nat} → Row k → Label → Prop
  pub : {k : Nat} → Row k → Label → Row (k+1) → Prop
  chart : {k : Nat} → (r : Row (k+1)) → (i : Label) → i ∈ cell r → Row k
  chartPerm : {k : Nat} → (r : Row (k+1)) → (i : Label) → i ∈ cell r → AtlasIndex
  seed : Row 0

variable {Row : Nat → Type} (t : Data Row)
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A sibling addressed through every deletion chart is a published row. A row is
available up to and including the wave printed in its death byte. -/
def siblings {k : Nat} (r : Row (k+1)) (d : Label) (accept : Row (k+1) → Prop) : Prop :=
  ∀ (i : Label) (hi : i ∈ t.cell r), ∃ s : Row (k+1),
    t.pub (t.chart r i hi) (idxLabel (t.chartPerm r i hi) d) s ∧ accept s

structure Verified (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Prop where
  size : ∀ {k} (r : Row k), (t.cell r).card=k
  chartImage : ∀ {k} (r : Row (k+1)) i (h : i ∈ t.cell r),
    t.cell (t.chart r i h) = image (t.chartPerm r i h) ((t.cell r).erase i)
  pubImage : ∀ {k} (r : Row k) d (s : Row (k+1)), t.pub r d s →
    ∃ z, t.cell s = image z (insert d (t.cell r))
  critical : ∀ {k} (r : Row k) d, t.criticalSlot r d → Cone.critical (matrix R) (insert d (t.cell r))
  seedSlots : ∀ (r : Row 0) d, t.criticalSlot r d ∨ ∃ s, t.pub r d s
  deathMask : ∀ {k} (r : Row (k+1)), k < 12 → 0 < t.death r →
    ∀ d ∉ t.cell r, ¬t.criticalSlot r d →
    siblings t r d (fun s => t.death s=0 ∨ t.death r ≤ t.death s) → d ∈ t.extra r
  finish : ∀ {k} (r : Row (k+1)), k < 12 → t.death r=0 →
    ∀ d ∉ t.cell r, siblings t r d (fun s => t.death s=0) →
    t.criticalSlot r d ∨ ∃ s, t.pub r d s
  separator : ∀ {k} (r : Row (k+1)), k < 12 → 0 < t.death r →
    sepOn (t.cell r) (t.cell r ∪ t.extra r)
  endpoint : ∀ {k} (r : Row (k+1)), k < 12 → t.death r=0 → ¬supports (t.cell r) R
  terminal : Row 13 → False

/-- Sufficient soundness of the concrete permutation table. AtlasTransfer supplies
this theorem for every one of the 40,320 atlas entries. -/
def ActionsSound : Prop := ∀ z : AtlasIndex, ∃ σ : Equiv.Perm Mark, ∃ L : FRelabel σ,
  ∀ d, idxLabel z d = L.labels d

def bad (a : Label → R) := effective a ∧ ¬Cone.critical (matrix R) (support a)

omit [IsStrictOrderedRing R] in
private theorem transport (act : ActionsSound) (z : AtlasIndex) {a : Label → R} (badA : bad a) :
    ∃ b : Label → R, bad b ∧ support b = image z (support a) ∧
      ∀ d : Label, idxLabel z d ∈ support b ↔ d ∈ support a := by
  obtain ⟨σ,L,same⟩ := act z
  let b := push L.toRelabel a
  have mem (d : Label) : L.labels d ∈ support b ↔ d ∈ support a := by
    simp [support_iff,b,push]
  have eq : support b = (support a).map L.labels.toEmbedding := by
    ext d
    obtain ⟨j,rfl⟩ := L.labels.surjective d
    simp [mem]
  have asImage (s : Cell) : image z s = s.map L.labels.toEmbedding := by
    ext d; simp only [image,Finset.mem_image,Finset.mem_map,Equiv.coe_toEmbedding,same]
  refine ⟨b,⟨push_effective _ a badA.1,fun h => badA.2 ((critical_map_iff L _).1 (eq ▸ h))⟩,
    eq.trans (asImage _).symm,fun i => ?_⟩
  rw [same]; exact mem i

private theorem image_sub (z : AtlasIndex) {C S : Cell} (sub : C⊆S) : image z C ⊆ image z S :=
  Finset.image_mono _ sub

private theorem no_bad_crit (ok : Verified t R) {k : Nat} {a : Label → R} (badA : bad a)
    {r : Row k} {d : Label} (subset : t.cell r⊆support a) (hd : d ∈ support a) :
    ¬ t.criticalSlot r d := fun h => badA.2 (Cone.critical_mono _ (Finset.insert_subset hd subset)
      (ok.critical r d h))

/-- Strong induction invariant. A protected parent has a positive pointer for
each further member of the design support. The child need not yet be known to survive. -/
def extension (k : Nat) (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Prop :=
  ∀ (r : Row k) (a : Label → R), bad a → t.cell r ⊆ support a →
    ∀ d ∈ support a, d ∉ t.cell r → ∃ s, t.pub r d s

/-- Sibling lookup on an earlier published parent. Both the chart and the pointed slot
may change coordinates. The returned sibling is protected in its own labels. -/
private theorem protected_sibling (act : ActionsSound) (ok : Verified t R) {k}
    (prev : extension t k R) (r : Row (k+1)) {a : Label → R} (badA : bad a)
    (sub : t.cell r ⊆ support a) {d : Label} (hd : d ∈ support a) (out : d ∉ t.cell r)
    (i : Label) (hi : i ∈ t.cell r) :
    ∃ s : Row (k+1), t.pub (t.chart r i hi) (idxLabel (t.chartPerm r i hi) d) s ∧
      ∃ b : Label → R, bad b ∧ t.cell s ⊆ support b := by
  let z := t.chartPerm r i hi
  obtain ⟨b,bb,be,mb⟩ := transport act z badA
  have ch := ok.chartImage r i hi
  change t.cell (t.chart r i hi)=image z ((t.cell r).erase i) at ch
  have small : t.cell (t.chart r i hi) ⊆ support b := by
    rw [ch,be]; exact image_sub _ ((Finset.erase_subset _ _).trans sub)
  have out' : idxLabel z d ∉ t.cell (t.chart r i hi) := by
    obtain ⟨_,L,same⟩ := act z
    rw [ch]; rintro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    rw [same,same] at eq
    exact out (L.labels.injective eq ▸ Finset.mem_of_mem_erase hj)
  obtain ⟨s,pub⟩ := prev (t.chart r i hi) b bb small _ ((mb _).2 hd) out'
  obtain ⟨v,ve⟩ := ok.pubImage _ _ _ pub
  obtain ⟨c,bc,ce,_⟩ := transport act v bb
  exact ⟨s,pub,c,bc,ve ▸ (ce ▸ image_sub _ (Finset.insert_subset ((mb _).2 hd) small))⟩

private theorem cannot_die (act : ActionsSound) (ok : Verified t R) {k} (hk : k<12)
    (prev : extension t k R) (r : Row (k+1)) {a : Label → R} (badA : bad a)
    (sub : t.cell r ⊆ support a) : t.death r = 0 := by
  have wave (w : Nat) : ∀ (r : Row (k+1)) (a : Label → R), t.death r=w → 0<w →
      bad a → t.cell r ⊆ support a → False := by
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro r a eq pos ba sub
      have mask : support a ⊆ t.cell r ∪ t.extra r := by
        intro d hd
        by_cases inside : d ∈ t.cell r
        · exact Finset.mem_union_left _ inside
        refine Finset.mem_union_right _ (ok.deathMask r hk (eq ▸ pos) d inside
          (no_bad_crit t ok ba sub hd) (fun i hi => ?_))
        obtain ⟨s,has,b,bb,ss⟩ := protected_sibling t act ok prev r ba sub hd inside i hi
        refine ⟨s,has,?_⟩
        by_cases sz : t.death s=0
        · exact Or.inl sz
        apply Or.inr; rw [eq]; by_contra! early
        exact ih _ early s b rfl (Nat.pos_of_ne_zero sz) bb ss
      exact anchor_separator_sound (ok.separator r hk (eq ▸ pos)) ba.1 sub mask
  by_contra nz
  exact wave _ r a rfl (Nat.pos_of_ne_zero nz) badA sub

private theorem extend_succ (act : ActionsSound) (ok : Verified t R) {k} (hk : k<12)
    (prev : extension t k R) : extension t (k+1) R := by
  intro r a ba sub d hd out
  have s0 := cannot_die t act ok hk prev r ba sub
  have sib : siblings t r d (fun s => t.death s=0) := by
    intro i hi
    obtain ⟨s,has,b,bb,ss⟩ := protected_sibling t act ok prev r ba sub hd out i hi
    exact ⟨s,has,cannot_die t act ok hk prev s bb ss⟩
  exact (ok.finish r hk s0 d out sib).resolve_left (no_bad_crit t ok ba sub hd)

private theorem extensions (act : ActionsSound) (ok : Verified t R) (k : Nat) (hk : k<13) :
    extension t k R := by
  induction k with
  | zero =>
    intro r a ba sub d hd _
    exact (ok.seedSlots r d).resolve_left (no_bad_crit t ok ba sub hd)
  | succ k ih => exact extend_succ t act ok (by omega) (ih (by omega))

private theorem image_card (act : ActionsSound) (z : AtlasIndex) (S : Cell) :
    (image z S).card = S.card := by
  obtain ⟨_,L,eq⟩ := act z
  exact Finset.card_image_of_injective _ (fun x y h => L.labels.injective (by simpa only [←eq] using h))

/-- Starting from the single empty seed, one may follow positive slots up to the
size of the design support, or up to the terminal frontier. Cardinality is invariant
when a selected slot transports the entire design to new labels. -/
private theorem climb (act : ActionsSound) (ok : Verified t R) (a : Label → R) (ba : bad a)
    (k : Nat) (hk : k≤13) (within : k≤(support a).card) :
    ∃ (r : Row k) (b : Label → R), bad b ∧ t.cell r⊆support b ∧ (support b).card=(support a).card := by
  induction k with
  | zero =>
    have seedEmpty := Finset.card_eq_zero.mp (ok.size t.seed)
    exact ⟨t.seed,a,ba,by simp [seedEmpty],rfl⟩
  | succ k ih =>
    obtain ⟨r,b,bb,sub,card⟩ := ih (by omega) (by omega)
    have fresh : ∃ d ∈ support b, d ∉ t.cell r := by
      by_contra! h
      have bound := Finset.card_le_card (show support b ⊆ t.cell r from h)
      have sz := ok.size r
      omega
    obtain ⟨d,hd,out⟩ := fresh
    obtain ⟨s,ptr⟩ := extensions t act ok k (by omega) r b bb sub d hd out
    obtain ⟨z,coord⟩ := ok.pubImage r d s ptr
    obtain ⟨c,cb,ce,_⟩ := transport act z bb
    refine ⟨s,c,cb,?_,?_⟩
    · rw [coord,ce]; exact image_sub z (Finset.insert_subset hd sub)
    · rw [ce,image_card act,card]

/-- Every nonzero effective design has critical support. The induction consumes
only certified positive pointers, the per-row comparisons, and the checked separators. -/
theorem critical_support (act : ActionsSound) (ok : Verified t R) (a : Label → R) (ha : effective a) :
    Cone.critical (matrix R) (support a) := by
  by_contra nc
  have ba : bad a := ⟨ha,nc⟩
  by_cases big : 13 ≤ (support a).card
  · obtain ⟨r,_⟩ := climb t act ok a ba 13 le_rfl big
    exact ok.terminal r
  · obtain ⟨d,hd⟩ := ha.2.2
    have pos := Finset.card_pos.mpr (show (support a).Nonempty from ⟨d,support_iff.mpr hd⟩)
    generalize h : (support a).card = n at pos big
    cases n with
    | zero => omega
    | succ k =>
      obtain ⟨r,b,bb,sub,card⟩ := climb t act ok a ba (k+1) (by omega) (by omega)
      have remain := cannot_die t act ok (by omega) (extensions t act ok k (by omega)) r bb sub
      have rev := (Finset.eq_of_subset_of_card_le sub (by rw [ok.size,card,h])).symm
      exact ok.endpoint r (by omega) remain ⟨b,bb.1,by rw [rev]⟩

/-- Geometric cone containment, directly from row-level evidence. -/
theorem cone_containment (act : ActionsSound) (ok : Verified t R) :
    ∀ a : Label → R, Cone.design (equation R) a → Cone.generated (matrix R) a :=
  contains_of_critical R (critical_support t act ok)

#print axioms critical_support
#print axioms cone_containment
end Overnight.PositiveTrace
