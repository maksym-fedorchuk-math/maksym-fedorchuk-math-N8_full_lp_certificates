import TraceAssembly

/-! Start-of-wave semantics of the parent row in OrbitHints.checkRow.
The archived wave byte counts from 1. Logical deletion wave u counts from 0.
The final pass uses the sentinel 255. -/
namespace Overnight.BitAtlasLogic
open N8Audit N8Audit.PartitionRelabel Overnight.TraceAssembly

/-- The semantic tag in the earlier (deletion-parent) atlas. For the genuine
other deletion facets of a new extension, the member tag is a chart error. -/
inductive FacetTag where
  | absent | member | critical | dies (u : Nat) | survivor
deriving DecidableEq, Repr

def FacetTag.code : FacetTag → Nat
  | .absent => 0
  | .member => 253
  | .critical => 254
  | .dies u => u+1
  | .survivor => 255

def FacetTag.inLevel : FacetTag → Prop
  | .dies _ | .survivor => True
  | _ => False

def FacetTag.valid : FacetTag → Prop
  | .dies u => u+1 < 128
  | _ => True

/-- After excluding a label of the parent and a saved critical extension, the
later-table test for publication in a survivor row is just positivity. Both
a child that will die at its own stage and a permanent survivor are published. -/
theorem published_iff_positive (t : FacetTag) (outside : t ≠ .member)
    (notCritical : t ≠ .critical) : t.inLevel ↔ 0 < t.code := by
  cases t <;> simp_all [FacetTag.inLevel,FacetTag.code]

/-- The two exclusions and integer comparison in the earlier-table lookup.
A member tag leads to an error in the executable. This predicate declines it. -/
def bytePass (threshold code : Nat) :=
  code ≠ 253 ∧ code ≠ 254 ∧ threshold ≤ code

/-- In a row with no malformed member lookup, the UInt8 comparisons used
by the executable have exactly the mathematical pass condition. -/
theorem byte_comparison (p w : UInt8) (h : p ≠ 253) :
    (!((p == 254) || decide (p < w))) = true ↔ bytePass w.toNat p.toNat := by
  have h253 : p.toNat ≠ 253 := by
    intro eq
    exact h (UInt8.toNat_inj.1 (eq : p.toNat = (253 : UInt8).toNat))
  have h254 : p = 254 ↔ p.toNat = 254 := UInt8.toNat_inj.symm
  simp [bytePass, h253, h254, UInt8.lt_iff_toNat_lt]

def FacetTag.atStart (t : FacetTag) (w : Nat) :=
  t.inLevel ∧ ∀ u < w, t ≠ .dies u

private theorem not_earlier (v w : Nat) : (∀ u < w, v ≠ u) ↔ w ≤ v := by
  constructor
  · intro h
    by_contra! hv
    exact h v hv rfl
  · intro h u hu
    omega

theorem atStart_iff_code (t : FacetTag) (w : Nat) (valid : t.valid) (small : w+1 ≤ 255) :
    t.atStart w ↔ bytePass (w+1) t.code := by
  cases t <;> simp_all [FacetTag.atStart,FacetTag.inLevel,FacetTag.valid,FacetTag.code,bytePass,not_earlier]
  all_goals omega

/-- At final comparison, all finite death waves are strictly below W. -/
theorem atFinish_iff_code (t : FacetTag) (W : Nat) (valid : t.valid)
    (completed : ∀ u, t = .dies u → u < W) :
    t.atStart W ↔ bytePass 255 t.code := by
  cases t <;> simp_all [FacetTag.atStart,FacetTag.inLevel,FacetTag.valid,FacetTag.code,bytePass,not_earlier]
  all_goals omega

/-- Deleting the distinguished new label gives C; deleting any other member
of T means deleting a member of C. This is the exact optimization used by
the loop, including the seed C = ∅. -/
theorem deletion_faces {ι : Type*} [DecidableEq ι] (Q : Finset ι → Prop)
    (C : Finset ι) (d : ι) (outside : d ∉ C) :
    (∀ i ∈ insert d C, Q ((insert d C).erase i)) ↔ Q C ∧ ∀ j ∈ C, Q ((insert d C).erase j) := by
  simp [Finset.erase_insert outside]

/-- A row indexed by the (transported) j-th facet of C and the new label d
is allowed to represent the untransported facet (C+j_new) minus j.
These are the semantic obligations for the two actual lookup fields. -/
structure Interprets (m : Masks) (k : Nat) (C : Cell) (d : Label) (tags : Label → FacetTag) : Prop where
  publishedTag : ∀ j ∈ C, (tags j).inLevel ↔ published k ((insert d C).erase j)
  deathTag : ∀ j ∈ C, ∀ u, tags j = .dies u ↔ m.dead k u ((insert d C).erase j)

theorem active_iff_other_facets (m : Masks) (k w : Nat) (C : Cell) (d : Label)
    (size : C.card = k) (outside : d ∉ C) (parent : published k C)
    (alive : ∀ u < w, ¬m.dead k u C) (child : ¬rejected (insert d C))
    (tags : Label → FacetTag) (interp : Interprets m k C d tags) :
    active m k w (insert d C) ↔ ∀ j ∈ C, (tags j).atStart w := by
  constructor
  · rintro ⟨⟨_,pub,_⟩,living⟩ j hj
    have hT : j ∈ insert d C := by simp [hj]
    refine ⟨(interp.publishedTag j hj).2 (pub j hT), ?_⟩
    exact fun u hu h => living j hT u hu ((interp.deathTag j hj u).1 h)
  · intro checks
    refine ⟨⟨by simp [outside,size],(deletion_faces _ C d outside).2
        ⟨parent,fun j hj => (interp.publishedTag j hj).1 (checks j hj).1⟩,child⟩,?_⟩
    apply (deletion_faces (fun F => ∀ u < w, ¬m.dead k u F) C d outside).2
    refine ⟨alive,?_⟩
    exact fun j hj u hu h => (checks j hj).2 u hu ((interp.deathTag j hj u).2 h)

theorem saved_critical_inactive (m : Masks) (k w : Nat) (T : Cell) (saved : rejected T) :
    ¬active m k w T := fun h => h.1.2.2 saved

theorem active_iff_death_row (m : Masks) (k w : Nat) (C : Cell) (d : Label)
    (size : C.card = k) (outside : d ∉ C) (parent : published k C)
    (alive : ∀ u < w, ¬m.dead k u C) (child : ¬rejected (insert d C))
    (tags : Label → FacetTag) (interp : Interprets m k C d tags)
    (valid : ∀ j ∈ C, (tags j).valid) (small : w+1 ≤ 255) :
    active m k w (insert d C) ↔ ∀ j ∈ C, bytePass (w+1) (tags j).code := by
  rw [active_iff_other_facets m k w C d size outside parent alive child tags interp]
  exact forall₂_congr fun j hj => atStart_iff_code (tags j) w (valid j hj) small

theorem active_iff_final_row (m : Masks) (k : Nat) (C : Cell) (d : Label)
    (size : C.card = k) (outside : d ∉ C) (parent : published k C)
    (alive : ∀ u < m.waves k, ¬m.dead k u C) (child : ¬rejected (insert d C))
    (tags : Label → FacetTag) (interp : Interprets m k C d tags)
    (valid : ∀ j ∈ C, (tags j).valid)
    (completed : ∀ j ∈ C, ∀ u, tags j = .dies u → u < m.waves k) :
    active m k (m.waves k) (insert d C) ↔ ∀ j ∈ C, bytePass 255 (tags j).code := by
  rw [active_iff_other_facets m k _ C d size outside parent alive child tags interp]
  exact forall₂_congr fun j hj => atFinish_iff_code (tags j) _ (valid j hj) (completed j hj)

/-- The physical earlier-table query uses the representative of C.erase j and
the transported added label. Its labelled extension is exactly the transported
other deletion facet. -/
theorem pointed_address {ι : Type*} [DecidableEq ι] (C H : Finset ι) (d j : ι)
    (outside : d ∉ C) (hj : j ∈ C) (σ : Equiv.Perm ι)
    (chart : (C.erase j).map σ.toEmbedding = H) :
    ((insert d C).erase j).map σ.toEmbedding = insert (σ d) H := by
  have h : j ≠ d := fun e => outside (e ▸ hj)
  rw [Finset.erase_insert_of_ne h.symm,Finset.map_insert,chart]
  rfl

/-- Reduce the interpretation of the j-th lookup to its pointed representative
and invariance of publication and wave-of-death under that chart. The two slot
hypotheses refer to the actual representative extension in the earlier atlas. -/
theorem interprets_of_pointed_slots (m : Masks) (k : Nat) (C : Cell) (d : Label)
    (out : d ∉ C) (tags : Label → FacetTag) (H : Label → Cell)
    (σ : Label → Equiv.Perm Label)
    (chart : ∀ j ∈ C, (C.erase j).map (σ j).toEmbedding = H j)
    (pubInv : ∀ j ∈ C, ∀ F, published k (F.map (σ j).toEmbedding) ↔ published k F)
    (deathInv : ∀ j ∈ C, ∀ u F, m.dead k u (F.map (σ j).toEmbedding) ↔ m.dead k u F)
    (pubSlot : ∀ j ∈ C, (tags j).inLevel ↔ published k (insert (σ j d) (H j)))
    (deathSlot : ∀ j ∈ C, ∀ u, tags j = .dies u ↔ m.dead k u (insert (σ j d) (H j))) :
    Interprets m k C d tags where
  publishedTag := by
    intro j hj
    rw [pubSlot j hj,← pointed_address C (H j) d j out hj (σ j) (chart j hj)]
    exact pubInv j hj _
  deathTag := by
    intro j hj u
    rw [deathSlot j hj u,← pointed_address C (H j) d j out hj (σ j) (chart j hj)]
    exact deathInv j hj u _

/-- The bit comparisons asserted by the rows, the earlier tags they use and
the interpretations of those tags. The comparisons are one-way here because
only containment in each recorded mask is needed in the proof. The replay
checks equality. -/
structure RowFacts (m : Masks) where
  tags : Nat → Cell → Label → Label → FacetTag
  correct : ∀ k < 13, ∀ C, published k C → ∀ d ∉ C,
    Interprets m k C d (tags k C d)
  valid : ∀ k < 13, ∀ C, published k C → ∀ d ∉ C, ∀ j ∈ C, (tags k C d j).valid
  completes : ∀ k < 13, ∀ C, published k C → ∀ d ∉ C, ∀ j ∈ C, ∀ u,
    tags k C d j = .dies u → u < m.waves k
  small : ∀ k < 13, ∀ w < m.waves k, w+1 ≤ 255
  deathBits : ∀ k < 13, ∀ w < m.waves k, ∀ C, published k C → m.dead k w C →
    ∀ d ∉ C, ¬rejected (insert d C) →
    (∀ j ∈ C, bytePass (w+1) (tags k C d j).code) → d ∈ m.extra k C
  finalBits : ∀ k < 13, ∀ C, published k C → (∀ u < m.waves k, ¬m.dead k u C) →
    ∀ d ∉ C, ¬rejected (insert d C) →
    (∀ j ∈ C, bytePass 255 (tags k C d j).code) → published (k+1) (insert d C)

private theorem active_parent (m : Masks) {k w} {C : Cell} {d : Label}
    (outside : d ∉ C) (child : active m k w (insert d C)) :
    C.card = k ∧ published k C ∧ (∀ u < w, ¬m.dead k u C) ∧ ¬rejected (insert d C) := by
  rcases child with ⟨⟨card,parents,ncrit⟩,living⟩
  refine ⟨by simpa [outside] using card,?_,?_,ncrit⟩
  · simpa [Finset.erase_insert outside] using parents d (Finset.mem_insert_self ..)
  · simpa [Finset.erase_insert outside] using living d (Finset.mem_insert_self ..)

/-- Both labelled mask fields of TraceAssembly.CheckedMasks follow from the
recorded per-parent bit comparisons and their interpretations. Separation
uses the independent certificates. -/
def checkedMasks_of_rows (m : Masks) (rows : RowFacts m)
    (separates : ∀ k < 13, ∀ w < m.waves k, ∀ C, m.dead k w C →
      sepOn C (C ∪ m.extra k C)) : CheckedMasks m where
  atDeath := by
    intro k hk w hw C dead d hd child
    obtain ⟨card,pu,al,nc⟩ := active_parent m hd child
    apply rows.deathBits k hk w hw C pu dead d hd nc
    exact (active_iff_death_row m k w C d card hd pu al nc _ (rows.correct k hk C pu d hd)
      (rows.valid k hk C pu d hd) (rows.small k hk w hw)).1 child
  atFinish := by
    intro k hk T child
    have ht : 0 < T.card := by rw [child.1.1]; omega
    obtain ⟨d,hd⟩ := Finset.card_pos.mp ht
    let C := T.erase d
    have eq : insert d C = T := Finset.insert_erase hd
    have out : d ∉ C := by simp [C]
    have child' : active m k (m.waves k) (insert d C) := eq.symm ▸ child
    obtain ⟨card,pu,al,nc⟩ := active_parent m out child'
    rw [← eq]
    apply rows.finalBits k hk C pu al d out nc
    exact (active_iff_final_row m k C d card out pu al nc _ (rows.correct k hk C pu d out)
      (rows.valid k hk C pu d out) (rows.completes k hk C pu d out)).1 child'
  separates := separates

#print axioms active_iff_death_row
#print axioms active_iff_final_row
#print axioms saved_critical_inactive
#print axioms byte_comparison
#print axioms interprets_of_pointed_slots
#print axioms pointed_address
#print axioms checkedMasks_of_rows

end Overnight.BitAtlasLogic
