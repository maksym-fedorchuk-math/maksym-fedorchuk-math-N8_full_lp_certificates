import FacetAddress
import AtlasComplete

namespace Overnight.AtlasRows
open N8Audit N8Audit.PartitionRelabel

def chartAction (k i t : Nat) : AtlasIndex :=
  ⟨facetPerm k i t % 40320,Nat.mod_lt _ (by decide)⟩

theorem chartAction_val {k i t : Nat} (checked : facetRowOK k i = true) (ht : t<k) :
    (chartAction k i t).val = facetPerm k i t :=
  Nat.mod_eq_of_lt (lookup_sound checked ht).2.1

theorem chart_maps_of_check {k i t : Nat} {j : Label} (checked : facetRowOK k i = true)
    (ht : t<k) (pos : j.val=memberAt k i t) :
    cellAt (k-1) (facetRow k i t) = atlasCell (chartAction k i t) ((cellAt k i).erase j) := by
  obtain ⟨_,_,_,hb,raw⟩ := lookup_sound checked ht
  apply (atlas_sends_iff _ _ _).mp
  intro n
  rw [chartAction_val checked ht]
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨x,hx,ne,map⟩ := (raw e.val).mp (mem_asCell.mp he)
    let d : Label := ⟨x,hb x hx⟩
    refine ⟨d,Finset.mem_erase.mpr ⟨?_,mem_asCell.mpr hx⟩,map⟩
    intro h
    exact ne ((congrArg Fin.val h).trans pos)
  · rintro ⟨d,hd,mapped⟩
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hd
    have uneq : d.val ≠ memberAt k i t := fun eq => ne (Fin.ext (eq.trans pos.symm))
    have hn := (raw n).mpr ⟨d.val,mem_asCell.mp hm,uneq,mapped⟩
    have aa := atlas_labels (chartAction k i t) d
    rw [chartAction_val checked ht, mapped] at aa
    exact ⟨⟨n,aa ▸ (idxLabel (chartAction k i t) d).isLt⟩,mem_asCell.mpr hn,rfl⟩
end Overnight.AtlasRows
