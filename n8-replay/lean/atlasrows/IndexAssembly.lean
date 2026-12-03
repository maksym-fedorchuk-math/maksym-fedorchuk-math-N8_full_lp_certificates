import PositivePrimal
import FrontierLookup
import AtlasComplete
import AtlasSoundness
import N8Picard

/-! Couple the row, grade, facet and transport checks. Every row index is bounded
by its published level size. Earlier comparisons are read at the position of the
actual deleted partition, with uniqueness justified by the sorted archive rows. -/
namespace Overnight.AtlasRows.Assembly
open N8Audit N8Audit.PartitionRelabel Overnight.PositiveTrace Overnight.N8Geometry

abbrev Row (k : Nat) := Fin (counts k)

structure Values where
  fr : Nat → Nat → Nat → Nat
  fp : Nat → Nat → Nat → Nat
  child : Nat → Nat → Nat → Nat
  tag : Nat → Nat → Nat → Nat
  death : Nat → Nat → Nat
  extra : Nat → Nat → Finset Label

structure Shapes : Prop where
  sorted : ∀ {k i}, i<counts k → (rowAt k i).Pairwise (· < ·)
  bounded : ∀ {k i d}, i<counts k → d∈rowAt k i → d<119
  size : ∀ {k i}, i<counts k → (cellAt k i).card=k

structure Facets (x : Values) : Prop extends Shapes where
  row_bound : ∀ {k i j}, i < counts (k+1) → j < k+1 → x.fr (k+1) i j < counts k
  perm_bound : ∀ {k i j}, i < counts (k+1) → j < k+1 → x.fp (k+1) i j < 40320
  coord : ∀ {k i j} (hi : i < counts (k+1)) (hj : j < k+1) (d : Label),
    memberAt (k+1) i j = d.val → cellAt k (x.fr (k+1) i j) =
      PositiveTrace.image ⟨x.fp (k+1) i j,perm_bound hi hj⟩ ((cellAt (k+1) i).erase d)

noncomputable def position {k i} {d : Label} (h : d ∈ cellAt k i) : Nat :=
  ((mem_cellAt_iff k i).1 h).choose
theorem pos_spec {k i} {d : Label} (h : d ∈ cellAt k i) :
    position h < k ∧ memberAt k i (position h) = d.val := ((mem_cellAt_iff k i).1 h).choose_spec

theorem position_eq (shape : Shapes) {k i j} (hi : i < counts k) (hj : j < k) {d : Label}
    (h : d ∈ cellAt k i) (eq : memberAt k i j = d.val) : position h = j := by
  have p := pos_spec h
  have nd : (rowAt k i).Nodup := (shape.sorted hi).imp (fun h => Nat.ne_of_lt h)
  rw [rowAt_eq_map] at nd
  have hm := (List.nodup_map_iff_inj_on (List.nodup_range (n := k))).1 nd
  exact hm _ (List.mem_range.mpr p.1) _ (List.mem_range.mpr hj) (p.2.trans eq.symm)

def grade (death : Nat) := if death=0 then 255 else death

structure Checks (x : Values) (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Prop where
  seed : ∀ d : Label, 0 < x.tag 0 0 d.val
  critical : ∀ {k i : Nat}, i < counts k → ∀ d : Label, x.tag k i d.val=254 →
    Cone.critical (matrix R) (insert d (cellAt k i))
  positive : ∀ {k i : Nat}, i < counts k → ∀ d : Label, 0<x.tag k i d.val → x.tag k i d.val ≠ 254 →
    let j := x.child k i d.val
    j < counts (k+1) ∧ x.tag k i d.val = grade (x.death (k+1) j) ∧
      ∃ z : AtlasIndex, sendsAtlas z (cellAt (k+1) j) (insert d (cellAt k i))
  wave : ∀ {k i : Nat}, 1≤k → k≤12 → i<counts k → ∀ d : Label,
    d∉cellAt k i → x.tag k i d.val ≠ 254 →
    (∀ j<k, let h := x.tag (k-1) (x.fr k i j)
                          ((OrbitHints.act OrbitHints.action (x.fp k i j) d.val)%119)
            h ≠ 254 ∧ grade (x.death k i) ≤ h) →
    (if x.death k i=0 then 0<x.tag k i d.val else d∈x.extra k i)
  bound : ∀ {k i}, 1≤k → k≤12 → i<counts k → x.death k i < 128
  sep : ∀ {k i}, k<13 → i<counts k → 0<x.death k i →
    N8Audit.sepOn (cellAt k i) (cellAt k i ∪ x.extra k i)

noncomputable def data (x : Values) (f : Facets x) : PositiveTrace.Data Row where
  cell := fun {k} r => cellAt k r.val
  death := fun {k} r => x.death k r.val
  extra := fun {k} r => x.extra k r.val
  criticalSlot := fun {k} r d => x.tag k r.val d.val = 254
  pub := fun {k} r d s => 0<x.tag k r.val d.val ∧ x.tag k r.val d.val≠254 ∧ s.val=x.child k r.val d.val
  chart := fun {k} r _ h => ⟨x.fr (k+1) r.val (position h), f.row_bound r.isLt (pos_spec h).1⟩
  chartPerm := fun {k} r _ h => ⟨x.fp (k+1) r.val (position h), f.perm_bound r.isLt (pos_spec h).1⟩
  seed := ⟨0,by decide⟩

theorem reverse {C D : Finset Label} (raw : ∃ z : AtlasIndex, sendsAtlas z D C) :
    ∃ z, D=PositiveTrace.image z C := by
  obtain ⟨σ,L,e⟩ := (raw_orbit_iff D C).1 raw
  have back : D = C.map (Finverse L).labels.toEmbedding := by
    rw [e]; ext d
    change d ∈ D ↔ _
    simp only [Finset.mem_map_equiv,Finverse,inverse,Equiv.symm_symm,Equiv.symm_apply_apply]
  obtain ⟨z,hm⟩ := (raw_orbit_iff C D).2 ⟨_,Finverse L,back⟩
  exact ⟨z,(atlas_sends_iff z C D).1 hm⟩

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable (x : Values) (f : Facets x) (ok : Checks x R)

include ok in
private theorem split_slot {k i} (hi : i<counts k) (d : Label) (hp : 0<x.tag k i d.val) :
    (data x f).criticalSlot (⟨i,hi⟩ : Row k) d ∨ ∃ s, (data x f).pub ⟨i,hi⟩ d s := by
  by_cases h : x.tag k i d.val=254
  · exact Or.inl h
  · exact Or.inr ⟨⟨x.child k i d.val,(ok.positive hi d hp h).1⟩,hp,h,rfl⟩

include ok in
/-- The raw wave loop quantifies over every deletion position. Strict sorting
identifies that position with the one addressed by the abstract sibling proof. -/
private theorem earlier {k} (r : Row (k+1)) (d : Label) (w : Nat) (hw : w≤255)
    (sib : PositiveTrace.siblings (data x f) r d
      (fun s => x.death (k+1) s.val=0 ∨ w≤x.death (k+1) s.val)) :
    ∀ j<k+1, let h := x.tag k (x.fr (k+1) r.val j)
                          ((OrbitHints.act OrbitHints.action (x.fp (k+1) r.val j) d.val)%119)
            h≠254 ∧ w≤h := by
  intro j hj
  have m : memberAt (k+1) r.val j ∈ rowAt (k+1) r.val := by
    rw [rowAt_eq_map]; exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  let e : Label := ⟨memberAt (k+1) r.val j,f.bounded r.isLt m⟩
  have em : e ∈ cellAt (k+1) r.val := (mem_cellAt_iff _ _).2 ⟨j,hj,rfl⟩
  obtain ⟨s,ptr,durable⟩ := sib e em
  have pe := position_eq f.toShapes r.isLt hj em (show memberAt (k+1) r.val j=e.val from rfl)
  let arg := idxLabel (⟨x.fp (k+1) r.val j,f.perm_bound r.isLt hj⟩ : AtlasIndex) d
  let pr := x.fr (k+1) r.val j
  change 0<x.tag k (x.fr (k+1) r.val (position em)) _ ∧
    x.tag k (x.fr (k+1) r.val (position em)) _≠254 ∧
    s.val=x.child k (x.fr (k+1) r.val (position em)) _ at ptr
  simp only [data,pe] at ptr
  obtain ⟨hp,hc,ht⟩ := ptr
  change 0<x.tag k pr arg.val at hp
  change x.tag k pr arg.val ≠ 254 at hc
  change s.val=x.child k pr arg.val at ht
  have g := (ok.positive (f.row_bound r.isLt hj) arg hp hc).2.1
  change x.tag k pr arg.val = grade (x.death (k+1) (x.child k pr arg.val)) at g
  rw [←ht] at g
  refine ⟨hc,?_⟩
  change w≤x.tag k pr arg.val
  rw [g]; rcases durable with hz|hle
  · simpa only [grade,hz,if_true] using hw
  · unfold grade; split
    · exact hw
    · exact hle

def verified : PositiveTrace.Verified (data x f) R where
  size := fun r => f.size r.isLt
  chartImage := fun r d h => f.coord r.isLt (pos_spec h).1 d (pos_spec h).2
  pubImage := by
    intro k r d s ptr
    obtain ⟨hp,hc,e⟩ := ptr
    have h := (ok.positive r.isLt d hp hc).2.2
    change ∃ z, cellAt (k+1) s.val = PositiveTrace.image z (insert d (cellAt k r.val))
    rw [e]; exact reverse h
  critical := fun r d h => ok.critical r.isLt d h
  seedSlots := by
    intro r d
    have eq : r.val=0 := by have n := r.isLt; change r.val<1 at n; omega
    exact split_slot x f ok r.isLt d (by simpa only [eq] using ok.seed d)
  deathMask := by
    intro k r hk pos d out hc sib
    change 0<x.death (k+1) r.val at pos
    have bound := ok.bound (by omega : 1≤k+1) (by omega) r.isLt
    have prev := earlier x f ok r d (x.death (k+1) r.val) (by omega) sib
    have result := ok.wave (by omega : 1≤k+1) (by omega) r.isLt d out hc
      (fun j hj => by simpa [grade,Nat.ne_of_gt pos] using prev j hj)
    simpa [Nat.ne_of_gt pos] using result
  finish := by
    intro k r hk hz d out sib
    change x.death (k+1) r.val=0 at hz
    by_cases crit : x.tag (k+1) r.val d.val=254
    · exact Or.inl crit
    have prev := earlier x f ok r d 255 le_rfl (by
      intro i hi
      obtain ⟨s,ptr,sz⟩ := sib i hi
      exact ⟨s,ptr,Or.inl sz⟩)
    have result := ok.wave (by omega : 1≤k+1) (by omega) r.isLt d out crit
      (fun j hj => by simpa [grade,hz] using prev j hj)
    exact split_slot x f ok r.isLt d (by simpa [hz] using result)
  separator := fun r hk h => ok.sep (by omega) r.isLt h
  endpoint := fun r _ _ => no_support_at (by omega) r.isLt
  terminal := fun r => Nat.not_lt_zero _ r.isLt

include x f ok in
theorem critical_support (a : Label → R) (eff : effective a) :
    Cone.critical (matrix R) (support a) :=
  PositiveTrace.critical_support _ atlas_actions_sound (verified x f ok) a eff

include f in
theorem rational_quotient (checks : Checks x ℚ)
    (D : rationalPicardPresentation) (fnef : ∀ j, 0≤evalF D j) :
    ∃ b : Label → ℚ, (∀ i, 0≤b i) ∧ D = boundaryClass b := by
  obtain ⟨d,rfl⟩ := all_classes_have_boundary_coefficients D
  obtain ⟨b,s,nn,eq⟩ := PositiveTrace.rational_effectivity _ atlas_actions_sound (verified x f checks) d
    (fun j => by simpa using fnef j)
  exact ⟨b,nn,boundaryClass_eq_of_rows d b s eq⟩

#print axioms rational_quotient
end Overnight.AtlasRows.Assembly
