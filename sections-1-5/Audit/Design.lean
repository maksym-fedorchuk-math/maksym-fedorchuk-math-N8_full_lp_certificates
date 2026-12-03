import Audit.Cyclic

namespace Audit

/-- Branches 0,1,2 represent X,Y,Z. Branch 3 holds the distinguished mark. -/
private def containsPair (parts : List (Fin 4)) (u v : Fin 4) : ℤ :=
  if u ∈ parts ∧ v ∈ parts then 1 else 0

/-- Contribution of the seven signed blocks to the multiplicity of a fixed pair
of distinct labels. u and v record their branch numbers and may agree. -/
def signedPairCount (full : Bool) (u v : Fin 4) : ℤ :=
  containsPair [0,1] u v + containsPair [0,2] u v + containsPair [1,2] u v
    - containsPair [0] u v - containsPair [1] u v - containsPair [2] u v
    - (if full then 0 else containsPair [0,1,2] u v)

theorem design_pair_balance : ∀ (full : Bool) (u v : Fin 4),
    (full = true → u ≠ 3 ∧ v ≠ 3) →
    signedPairCount full u v = (if full then 1 else 0) := by decide

/-- Unordered proper bipartitions and four nonempty unlabeled blocks at n=8.
The second expression counts surjections by inclusion-exclusion before dividing by 4!. -/
theorem eight_input_counts :
    ((2^8-2-2*8 : ℤ)/2 = 119) ∧
    ((4^8-4*3^8+6*2^8-4 : ℤ)/24 = 1701) := by decide

end Audit
