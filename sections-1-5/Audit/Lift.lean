import Audit.Consequences
import Mathlib.Data.Finset.Lattice.Fold

namespace Audit

section Supports
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, DecidableEq (G i)]
def coordSupport (x : ∀ i, G i) : Finset ι := Finset.univ.filter (fun i => x i ≠ 0)

theorem disjoint_add (x y : ∀ i, G i) (h : Disjoint (coordSupport x) (coordSupport y)) :
    coordSupport (x+y) = coordSupport x ∪ coordSupport y := by
  ext i
  have no : i ∈ coordSupport x → i ∉ coordSupport y := fun hi => Finset.disjoint_left.mp h hi
  by_cases hx : x i = 0 <;> by_cases hy : y i = 0
  all_goals simp_all [coordSupport,Pi.add_apply]

/-- The F-nef inequality on disjoint sets gives the zero-face inequality on group
triples by an equality of the seven terms. The value of f on the empty set is free. -/
theorem disjoint_lift (f : Finset ι → ℚ) (x y z : ∀ i, G i)
    (xy : Disjoint (coordSupport x) (coordSupport y))
    (xz : Disjoint (coordSupport x) (coordSupport z))
    (yz : Disjoint (coordSupport y) (coordSupport z)) :
    f (coordSupport x)+f (coordSupport y)+f (coordSupport z)+f (coordSupport (x+y+z))
      -f (coordSupport (x+y))-f (coordSupport (x+z))-f (coordSupport (y+z)) =
    f (coordSupport x)+f (coordSupport y)+f (coordSupport z)
      +f (coordSupport x ∪ coordSupport y ∪ coordSupport z)
      -f (coordSupport x ∪ coordSupport y)-f (coordSupport x ∪ coordSupport z)
      -f (coordSupport y ∪ coordSupport z) := by
  have both : Disjoint (coordSupport (x+y)) (coordSupport z) := by
    rw [disjoint_add x y xy,Finset.disjoint_union_left]; exact ⟨xz,yz⟩
  rw [disjoint_add _ _ both,disjoint_add _ _ xy,disjoint_add _ _ xz,disjoint_add _ _ yz]

end Supports

/-- A single bound gives F-nefness on a complete finite list of tests. -/
theorem lift_finite_tests (f g : ℤ → ℚ) (tests : List (ℤ × ℤ × ℤ))
    (nonneg : ∀ q ∈ tests, 0 ≤ pairing g q.1 q.2.1 q.2.2)
    (zeros : ∀ q ∈ tests, pairing g q.1 q.2.1 q.2.2 = 0 → 0 ≤ pairing f q.1 q.2.1 q.2.2) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ t ≥ C, ∀ q ∈ tests,
      0 ≤ pairing (fun x => f x+t*g x) q.1 q.2.1 q.2.2 := by
  simpa only [pairing_linear] using finite_perturbation tests
    (fun q => pairing f q.1 q.2.1 q.2.2) (fun q => pairing g q.1 q.2.1 q.2.2) nonneg zeros

end Audit
