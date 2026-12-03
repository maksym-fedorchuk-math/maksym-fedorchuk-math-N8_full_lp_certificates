import Audit.Consequences
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel

/-! Section 5, combinatorial proof of the ascent lemma. A cut is specified
by the ordinary vertices on one side, and by the sides of the distinguished
vertices. The formulas sum the edge weights of the paper. -/
namespace Audit.Ascent
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
open Finset

def GroupFNef (f : G → ℚ) : Prop :=
  ∀ x y z, 0 ≤ f x + f y + f z + f (x+y+z) - f (x+y) - f (x+z) - f (y+z)

theorem midpoint (f : G → ℚ) (even : ∀ x, f (-x) = f x) (hne : GroupFNef f) (A a : G) :
    0 ≤ f A + f (A+(a+a)) + 2*f a - 2*f (A+a) - f (a+a) := by
  have h := hne A (-(A+(a+a))) a
  rw [show A + -(A+(a+a)) + a = -a by abel,
      show A + -(A+(a+a)) = -(a+a) by abel,
      show -(A+(a+a)) + a = -(A+a) by abel] at h
  simp only [even] at h
  linarith

/-- Ordinary-to-ordinary edges crossing C. -/
def cross (w : ι → ι → ℚ) (C : Finset ι) : ℚ :=
  ∑ i ∈ C, ∑ j ∈ Cᶜ, w i j

/-- Ordinary-to-merged-vertex edges crossing C, depending on the side
of the merged vertex. -/
def incident (t : ι → ℚ) (C : Finset ι) (b : Bool) : ℚ :=
  if b then ∑ i ∈ Cᶜ, t i else ∑ i ∈ C, t i

def oldCut (w : ι → ι → ℚ) (t : ι → ℚ) (C : Finset ι) (b : Bool) :=
  cross w C + incident t C b

/-- Each old incident edge is replaced by two edges of half its weight.
The new twin-to-twin edge contributes h just when the two lie apart. -/
def newCut (w : ι → ι → ℚ) (t : ι → ℚ) (h : ℚ) (C : Finset ι) (b d : Bool) :=
  cross w C + incident t C b / 2 + incident t C d / 2 + (if b = d then 0 else h)

def mass (v : ι → G) (C : Finset ι) := ∑ i ∈ C, v i
def oldMass (v : ι → G) (a : G) (C : Finset ι) (b : Bool) :=
  mass v C + if b then a+a else 0
def newMass (v : ι → G) (a : G) (C : Finset ι) (b d : Bool) :=
  mass v C + (if b then a else 0) + (if d then a else 0)

/-- The repeated-part ascent maintains every cut lower bound and every
singleton equality. Both complementary orientations of a cut are included;
the empty and full old cuts may be included under normalization f(0)=0
and total mass zero. -/
theorem split_preserves (f : G → ℚ) (even : ∀ x, f (-x) = f x) (hne : GroupFNef f)
    (w : ι → ι → ℚ) (t : ι → ℚ) (v : ι → G) (a : G)
    (bound : ∀ C b, f (oldMass v a C b) ≤ oldCut w t C b)
    (sing : ∀ C b, C.card + b.toNat = 1 → f (oldMass v a C b) = oldCut w t C b) :
    let h := f a - f (a+a) / 2
    (∀ C b d, f (newMass v a C b d) ≤ newCut w t h C b d) ∧
    (∀ C b d, C.card + b.toNat + d.toNat = 1 →
      f (newMass v a C b d) = newCut w t h C b d) := by
  dsimp only
  constructor
  · intro C b d
    have l := bound C false
    have r := bound C true
    have m := midpoint f even hne (mass v C) a
    simp only [oldMass,oldCut,Bool.false_eq_true,if_false,if_true,add_zero] at l r
    cases b <;> cases d <;> simp [newMass,newCut,add_assoc] <;> linarith
  · intro C b d hsize
    cases b <;> cases d
    · have h := sing C false (by simpa using hsize)
      simp [newMass,newCut,oldMass,oldCut] at h ⊢
      linarith
    · have hcard : C.card = 0 := by simpa using hsize
      have hC : C = ∅ := Finset.card_eq_zero.mp hcard
      subst C
      have h := sing ∅ true (by simp)
      simp [newMass,newCut,oldMass,oldCut,mass,cross,incident] at h ⊢
      linarith
    · have hcard : C.card = 0 := by simpa using hsize
      have hC : C = ∅ := Finset.card_eq_zero.mp hcard
      subst C
      have h := sing ∅ true (by simp)
      simp [newMass,newCut,oldMass,oldCut,mass,cross,incident] at h ⊢
      linarith
    · simp at hsize

#print axioms split_preserves
end Audit.Ascent
