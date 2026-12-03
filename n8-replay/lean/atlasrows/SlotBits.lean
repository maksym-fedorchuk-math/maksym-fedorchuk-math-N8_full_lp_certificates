import SlotWord
import FrontierSemantics
import Init.Data.UInt.Bitwise

/-! Exact two-word bit masks for the 119 proper partitions. -/
namespace Overnight.SlotBits
open N8Audit

theorem same_eq {a b : Mask} (h : same a b = true) : a = b := by
  cases a; cases b; simpa [same] using h

def has (a : Mask) (x : Label) : Bool :=
  if x.val < 64 then a.lo.toNat.testBit x.val else a.hi.toNat.testBit (x.val-64)

theorem has_join (a b : Mask) (x : Label) : has (join a b) x = (has a x || has b x) := by
  by_cases h : x.val < 64 <;> simp [has,join,h,Nat.testBit_or]

theorem has_one_fin : ∀ (a b : Label), has (one a.val) b = decide (a = b) := by native_decide
theorem has_zero : ∀ x : Label, has zero x = false := by native_decide
theorem has_one (n : Nat) (x : Label) : has (one n) x = decide (n = x.val) := by
  by_cases h : n < 119
  · simpa [Fin.ext_iff] using has_one_fin ⟨n,h⟩ x
  · have h64 : ¬ n < 64 := by omega
    have ne : n ≠ x.val := by have := x.isLt; omega
    simp [one,h,h64,has_zero,ne]

theorem has_collect (f : Nat → Nat) (n : Nat) (x : Label) :
    has (collect f n) x = true ↔ ∃ j < n, f j = x.val := by
  induction n with
  | zero => simp [collect,has_zero]
  | succ n ih =>
    simp only [collect,has_join,Bool.or_eq_true,has_one,decide_eq_true_eq,ih]
    constructor
    · rintro (he|⟨j,hj,he⟩)
      · exact ⟨n,by omega,he⟩
      · exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases eq : j = n
      · exact Or.inl (eq ▸ he)
      · exact Or.inr ⟨j,by omega,he⟩
end Overnight.SlotBits
