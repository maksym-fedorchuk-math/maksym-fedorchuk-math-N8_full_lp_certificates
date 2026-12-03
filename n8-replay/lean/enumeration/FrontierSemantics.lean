import Lean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-! Semantic checks for frontier designs. The coefficient field can be ℝ. A
support may be a proper subset of the cell. The zero design is excluded. -/
namespace N8Audit
open scoped BigOperators

abbrev Label := Fin 119
abbrev Mark := Fin 8
abbrev PairAtMark := Fin 21

/-- Increasing lists in size-lex order, exactly as in the enumeration. -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => (choose n xs).map (x :: ·) ++ choose (n+1) xs

def sideList := ([2,3,4,5,6].flatMap fun n => choose n (List.range 7)).toArray

def pairLists := ((List.range 8).map fun t => (choose 2 ((List.range 8).erase t)).toArray).toArray

/-- A root distinguishes the part *omitting* itself, even when the stored side
was indexed using a different distinguished mark. -/
def hits (d : Nat) (t p : Nat) : Bool :=
  let side := sideList[d]?.getD []
  let pair := (pairLists[t]?.getD #[])[p]?.getD []
  pair.all (fun x => side.contains x != side.contains t)

def N (d : Nat) (t p : Nat) : ℤ := if hits d t p then 1 else 0

theorem geometry : sideList.size = 119 ∧ pairLists.size = 8 ∧
    (∀ t : Mark, pairLists[t.val]!.size = 21) ∧
    (∀ t : Mark, ∀ d : Label, ∃ p : PairAtMark, hits d.val t.val p.val = true) := by
  native_decide

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def support (a : Label → R) : Finset Label := Finset.univ.filter fun d => 0 < a d

def mass (a : Label → R) (t : Mark) (p : PairAtMark) : R :=
  ∑ d, a d * (N d.val t.val p.val : R)

def balanced (a : Label → R) : Prop :=
  ∀ t : Mark, ∀ p : PairAtMark, mass a t p = mass a t 0

def effective (a : Label → R) : Prop :=
  balanced a ∧ (∀ d, 0 ≤ a d) ∧ ∃ d, 0 < a d

def covers (C : Finset Label) : Prop :=
  ∀ t : Mark, ∀ p : PairAtMark, ∃ d ∈ C, hits d.val t.val p.val = true

def supports (C : Finset Label) (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Prop :=
  ∃ a : Label → R, effective a ∧ support a ⊆ C

omit [IsStrictOrderedRing R] in
theorem support_iff {a : Label → R} {d : Label} : d ∈ support a ↔ 0 < a d := by simp [support]

theorem mass_pos {a : Label → R} (ha : effective a) (t : Mark) (p : PairAtMark) :
    0 < mass a t p := by
  obtain ⟨hbal,hn,d,hd⟩ := ha
  obtain ⟨q,hq⟩ := geometry.2.2.2 t d
  rw [hbal t p, ← hbal t q]
  apply Finset.sum_pos'
  · intro d _
    apply mul_nonneg (hn d)
    dsimp [N]
    split <;> simp
  · exact ⟨d,Finset.mem_univ _,by simpa [N, hq] using hd⟩

theorem effective_covers {C : Finset Label} (ha : supports C R) : covers C := by
  obtain ⟨a,hd,hm⟩ := ha
  intro t p
  by_contra! none
  have zero : mass a t p = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    by_cases h : 0 < a d
    · have hh := none d (hm (support_iff.mpr h))
      simp [N,hh]
    · have hz : a d = 0 := le_antisymm (le_of_not_gt h) (hd.2.1 d)
      simp [hz]
  exact (mass_pos hd t p).ne' zero

def score (z : PairAtMark → ℤ) (d : Nat) (t : Nat) : ℤ :=
  ∑ p : PairAtMark, N d t p.val * z p

theorem separator_excludes {C : Finset Label} (t : Mark) (z : PairAtMark → ℤ)
    (hz : ∑ p, z p = 0) (hpos : ∀ d ∈ C, 0 < score z d.val t.val) :
    ¬ supports C R := by
  rintro ⟨a, he, hc⟩
  have hp : 0 < ∑ d, a d * (score z d.val t.val : R) := by
    apply Finset.sum_pos'
    · intro d _
      by_cases h : 0 < a d
      · exact (mul_pos h (Int.cast_pos.mpr (hpos d (hc (support_iff.mpr h))))).le
      · have eq : a d = 0 := le_antisymm (le_of_not_gt h) (he.2.1 d)
        simp [eq]
    · obtain ⟨d,hd⟩ := he.2.2
      exact ⟨d,Finset.mem_univ _,mul_pos hd (Int.cast_pos.mpr (hpos d (hc (support_iff.mpr hd))))⟩
  have hzero : (∑ p, (z p : R)) = 0 := by
    rw [← Int.cast_sum, hz, Int.cast_zero]
  have h : ∑ d, a d * (score z d.val t.val : R) = 0 := by
    simp only [score,Int.cast_sum,Int.cast_mul,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    change (∑ p : PairAtMark, mass a t p * (z p : R)) = 0
    simp_rw [he.1 t]
    rw [← Finset.mul_sum, hzero, mul_zero]
  exact hp.ne' h

#print axioms mass_pos
#print axioms effective_covers
#print axioms separator_excludes
end N8Audit
