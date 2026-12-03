import Audit.Total

namespace Audit

def supertotal30 (x : ℤ) : ℤ :=
  total 2 x + total 3 x + total 5 x + total 6 x + total 10 x + total 15 x

/-- Columns correspond to primes 2,3,5. The fourth tail is -1 in all three. -/
theorem example_CRT :
    ([15,10,6,29] : List ℤ).map (fun a => (a%2,a%3,a%5)) =
      [(1,0,0),(0,1,0),(0,0,1),(1,2,4)] ∧
    (15+10+6+29 : ℕ) = 60 ∧ (1+1+30+28 : ℕ) = 60 := by decide

set_option maxRecDepth 8000 in
theorem example_zero : pairing supertotal30 1 1 30 = 0 := by decide

/-- Boundary intersection for a pair of singleton branches on an F-curve. -/
theorem example_boundary : pairing (fun s : ℤ => if s = 3 then -1 else 0) 1 2 4 = 1 := by decide

end Audit
