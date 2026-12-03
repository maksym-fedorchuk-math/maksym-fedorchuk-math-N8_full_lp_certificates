import RealWaves
import FrontierSeparators

/-! A concrete control for the strict-on-parent quantifier. The seven singleton
mark-complement blocks carry unit weights. On adjoining the pair 01, there is
still a design on the smaller set, although the enlarged parent, if childless,
would pass the strong-deadend inequality. -/
namespace N8Audit.AnchorExample

def star : List Nat := [112,113,114,115,116,117,118]
def enlarged := asCell (0 :: star)

/-- Pair coefficients +01 +23 -02 -13 have zero incident sum at each vertex.
They therefore vanish on all blocks of size six and are positive on the pair 01. -/
def trade (p : PairAtMark) : ℤ :=
  match p.val with
  | 0 | 11 => 1
  | 1 | 7 => -1
  | _ => 0

theorem has_smaller_design : supports enlarged ℚ := by
  refine ⟨unitWeight star,?_,?_⟩
  · unfold effective balanced
    native_decide
  · change ∀ ⦃d : Label⦄, d ∈ support (unitWeight star) → d ∈ enlarged
    native_decide

theorem anchor_infeasible : sepOn enlarged enlarged := by
  refine ⟨7,trade,?_,?_,?_⟩ <;> native_decide

#print axioms has_smaller_design
#print axioms anchor_infeasible
end N8Audit.AnchorExample
