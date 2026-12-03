import ArchivedCells
namespace Overnight.AtlasRows
open N8Audit

/-- A linear pass verifies strict row order and the range of the partition IDs.
The lower bound for each next entry is its predecessor plus one. -/
def checkShape (lo : Nat) : List Nat → Bool
  | [] => true
  | x :: rest => decide (lo ≤ x ∧ x < 119) && checkShape (x+1) rest

theorem checkShape_sound (l : List Nat) (lo : Nat) (hc : checkShape lo l = true) :
    (∀ d ∈ l, lo ≤ d ∧ d < 119) ∧ l.Pairwise (· < ·) := by
  induction l generalizing lo with
  | nil => simp
  | cons x rest ih =>
    simp only [checkShape, Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨bounds,sorted⟩ := ih _ hc.2
    constructor
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact hc.1
      · have h := bounds d hd
        omega
    · exact List.pairwise_cons.mpr ⟨fun d hd => (bounds d hd).1, sorted⟩

theorem card_asCell (l : List Nat) (bounded : ∀ d ∈ l, d < 119)
    (nd : l.Nodup) : (asCell l).card = l.length := by
  have h : (asCell l).image Fin.val = l.toFinset := by
    ext x
    constructor
    · intro hx
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
      simpa using (mem_asCell.mp hd)
    · intro hx
      have hxl : x ∈ l := by simpa using hx
      exact Finset.mem_image.mpr ⟨⟨x,bounded x hxl⟩,mem_asCell.mpr hxl,rfl⟩
  calc
    _ = ((asCell l).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = l.length := by rw [h,List.card_toFinset,nd.dedup]

end Overnight.AtlasRows
