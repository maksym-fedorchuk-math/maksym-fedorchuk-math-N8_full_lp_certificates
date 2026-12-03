import PositiveSlotCore
import AtlasComplete

namespace Overnight.AtlasRows.Assembly
open N8Audit N8Audit.PartitionRelabel Overnight.PositiveSlots Overnight.N8Geometry

theorem sends_of_hits {C D : Finset Label} {p : Nat} (bound : p<40320)
    (hits : Hits p C D) : sendsAtlas ⟨p,bound⟩ C D := by
  intro n
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hits x).1 hx
  · rintro ⟨d,hd,hn⟩
    let z : AtlasIndex := ⟨p,bound⟩
    let x := idxLabel z d
    have eq : x.val=OrbitHints.act OrbitHints.action p d.val := atlas_labels z d
    exact ⟨x,(hits x).2 ⟨d,hd,eq.symm⟩,eq.trans hn⟩

theorem archived_source_critical (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {i : Nat} (hi : i<criticalTable.size) : Cone.critical (matrix R) (sourceCritical i) := by
  let w := criticalTable[i]
  have h : w ∈ CriticalArchive.witnesses := by
    change criticalTable[i] ∈ CriticalArchive.witnesses
    simpa only [criticalTable, List.getElem_toArray] using
      (List.getElem_mem (l := CriticalArchive.witnesses) (n := i) (by simpa [criticalTable] using hi))
  simpa [sourceCritical,getElem!_pos,hi,w] using CriticalArchive.all_archived_critical R w h

theorem critical_of_hits (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {i p : Nat} (hi : i<criticalTable.size) (hp : p<40320) {C : Finset Label}
    (h : Hits p (sourceCritical i) C) : Cone.critical (matrix R) C := by
  obtain ⟨_,hc⟩ := raw_atlas_design_and_critical (R := R) ⟨p,hp⟩ (sends_of_hits hp h)
  exact hc.2 (archived_source_critical R hi)

#print axioms critical_of_hits
end Overnight.AtlasRows.Assembly
