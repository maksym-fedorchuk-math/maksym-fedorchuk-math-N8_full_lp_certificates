/-- The numerical assertion is evaluated on the existing FrontierChunk.byte
constants, through the public row accessor used in all downstream checks. -/
def allShapes : Bool :=
  every (fun k => every (fun i => checkShape 0 (rowAt k i)) (counts k)) 13

set_option maxRecDepth 100000 in
theorem checked_shapes : allShapes = true := by native_decide

theorem valid_level {k i : Nat} (hi : i < counts k) : k < 13 := by
  by_contra! hh
  have hz : counts k = 0 := by unfold counts; split <;> omega
  omega

theorem row_shape {k i : Nat} (hi : i < counts k) :
    (∀ d ∈ rowAt k i, 0 ≤ d ∧ d < 119) ∧ (rowAt k i).Pairwise (· < ·) :=
  checkShape_sound _ _ (every_sound (every_sound checked_shapes k (valid_level hi)) i hi)

theorem row_sorted {k i : Nat} (hi : i < counts k) : (rowAt k i).Pairwise (· < ·) :=
  (row_shape hi).2

theorem row_bounded {k i d : Nat} (hi : i < counts k) (hd : d ∈ rowAt k i) : d < 119 :=
  ((row_shape hi).1 d hd).2

theorem card_cellAt {k i : Nat} (hi : i < counts k) : (cellAt k i).card = k := by
  rw [cellAt,card_asCell _ (fun _ hd => row_bounded hi hd) ((row_sorted hi).imp (fun h => Nat.ne_of_lt h)),rowAt_length]

#print axioms archived_at
#print axioms no_support_at
#print axioms card_cellAt
