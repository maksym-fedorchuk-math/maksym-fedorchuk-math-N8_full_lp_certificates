import DeadAtlasRows

namespace Overnight.AtlasRows
open N8Audit

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A strong deadend excludes every design positive on the entire parent and
supported in its recorded available union, including the parent itself. -/
theorem archived_deadend_excludes_extension {k i : Nat} (hk : k<13)
    (hi : i<counts k) (hd : 0<deathAt k i) {a : Label → R} (ha : effective a)
    (anchor : cellAt k i ⊆ support a) (allowed : support a ⊆ cellAt k i ∪ extraAt k i) : False :=
  anchor_separator_sound (separatorAt hk hi hd) ha anchor allowed

theorem archived_deadend_excludes_exact_support {k i : Nat} (hk : k<13)
    (hi : i<counts k) (hd : 0<deathAt k i) {a : Label → R} (ha : effective a)
    (exactParent : support a = cellAt k i) : False := by
  apply archived_deadend_excludes_extension hk hi hd ha
  · rw [exactParent]
  · rw [exactParent]
    exact Finset.subset_union_left

#print axioms archived_deadend_excludes_exact_support
end Overnight.AtlasRows
