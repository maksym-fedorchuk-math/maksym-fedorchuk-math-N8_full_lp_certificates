import IndexAssembly
import EntryMeaning
import FacetGeometric
import WaveChecks

/-! Interpretation of the scalar checks on the actual facet, grade and endpoint arrays.
This layer can be checked before the final native computation of every level. -/
namespace Overnight.AtlasRows.Binding
open N8Audit N8Audit.PartitionRelabel Overnight.N8Geometry Overnight.AtlasRows.Assembly
open Overnight.PositiveSlots

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

abbrev GetSlot := Nat → Nat → Nat → Nat

def numbers (child : GetSlot) : Values := ⟨facetRow,facetPerm,child,slotTag,deathAt,extraAt⟩

structure Evidence (child perm : GetSlot) : Prop where
  shape : Shapes
  facet : ∀ {k i : Nat}, 0<k → i<counts k → facetRowOK k i = true
  pointer : ∀ (k i : Nat), i<counts k → ∀ d : Label, 0<slotTag k i d.val →
    perm k i d.val < 40320 ∧
      (if slotTag k i d.val=254 then child k i d.val < criticalTable.size ∧
          Hits (perm k i d.val) (sourceCritical (child k i d.val)) (insert d (cellAt k i))
       else child k i d.val < counts (k+1) ∧
         slotTag k i d.val = (if deathAt (k+1) (child k i d.val)=0 then 255 else deathAt (k+1) (child k i d.val)) ∧
         Hits (perm k i d.val) (cellAt (k+1) (child k i d.val)) (insert d (cellAt k i)))
  waves : ∀ {k i : Nat}, 1≤k → k≤12 → i<counts k → rowWave k i = true
  separator : ∀ {k i : Nat}, k<13 → i<counts k → 0<deathAt k i →
    N8Audit.sepOn (cellAt k i) (cellAt k i ∪ extraAt k i)

variable {child perm : GetSlot} (e : Evidence child perm)

include e in
theorem facets : Facets (numbers child) where
  toShapes := e.shape
  row_bound := fun {k} {i} {j} hi hj =>
    (lookup_sound (e.facet (Nat.succ_pos k) hi) hj).1
  perm_bound := fun {k} {i} {j} hi hj =>
    (lookup_sound (e.facet (Nat.succ_pos k) hi) hj).2.1
  coord := by
    intro k i j hi hj d val
    have ok := e.facet (Nat.succ_pos k) hi
    have asIndex : chartAction (k+1) i j =
        ⟨facetPerm (k+1) i j,(lookup_sound ok hj).2.1⟩ := Fin.ext (chartAction_val ok hj)
    have h := chart_maps_of_check ok hj val.symm
    rw [asIndex] at h
    exact h

include e in
theorem checks (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Checks (numbers child) R where
  seed := seed_tags
  positive := by
    intro k i hi d hpos noncrit
    change slotTag k i d.val≠254 at noncrit
    obtain ⟨bound,h⟩ := e.pointer k i hi d hpos
    rw [if_neg noncrit] at h
    exact ⟨h.1,h.2.1,⟨perm k i d.val,bound⟩,sends_of_hits bound h.2.2⟩
  critical := by
    intro k i hi d iscrit
    change slotTag k i d.val=254 at iscrit
    obtain ⟨bound,h⟩ := e.pointer k i hi d (by omega)
    rw [if_pos iscrit] at h
    exact critical_of_hits R h.1 bound h.2
  wave := fun hk hK hi d out hc earlier => case_of_row d (e.waves hk hK hi) out hc earlier
  bound := fun hk hK hi => death_bound_of_row (e.waves hk hK hi)
  sep := fun hk hi h => e.separator hk hi h

include e in
theorem cells (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (C : Finset Label) :
    Cone.critical (matrix R) C ∨ ¬supports C R := by
  by_cases yes : Cone.critical (matrix R) C
  · exact Or.inl yes
  · right
    rintro ⟨a,ha,sub⟩
    exact yes (Cone.critical_mono _ sub (Assembly.critical_support _ (facets e) (checks e R) a ha))

include e in
theorem containment (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∀ a : Label → R, Cone.design (equation R) a → Cone.generated (matrix R) a :=
  PositiveTrace.cone_containment _ atlas_actions_sound (verified _ (facets e) (checks e R))

include e in
theorem strong_F (D : rationalPicardPresentation) (fnef : ∀ j, 0≤evalF D j) :
    ∃ b : Label → ℚ, (∀ i, 0≤b i) ∧ D=boundaryClass b :=
  rational_quotient _ (facets e) (checks e ℚ) D fnef

#print axioms strong_F
end Overnight.AtlasRows.Binding
