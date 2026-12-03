import Alternatives

/-! The finite-dimensional separation theorem invoked in the paper, derived from
the independently proved field-valued theorem of alternatives. -/
namespace Overnight.Cone
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n m : ℕ}

private def membershipRows (A : Fin n → Fin m → K) (x : Fin n → K) :
    (Fin n ⊕ Fin n) ⊕ Fin m → Polyhedron.Row K m
  | .inl (.inl i) => ⟨x i,0,fun j => -A i j⟩
  | .inl (.inr i) => ⟨-x i,0,A i⟩
  | .inr j => ⟨0,0,fun k => if j=k then -1 else 0⟩

private theorem feasible_iff_generated (A : Fin n → Fin m → K) (x : Fin n → K) :
    Polyhedron.imp (membershipRows A x) 0 ↔ generated A x := by
  constructor
  · rintro ⟨w,r⟩
    refine ⟨w,fun j => ?_,funext fun i => ?_⟩
    · simpa [membershipRows,Polyhedron.Row.eval,ite_mul] using r (.inr j)
    · have h := r (.inl (.inl i)); have g := r (.inl (.inr i))
      simp [membershipRows,Polyhedron.Row.eval] at h g
      change (∑ j, A i j*w j) = x i; linarith
  · rintro ⟨w,nw,rfl⟩
    refine ⟨w,fun j => ?_⟩
    rcases j with (i|j)
    · rcases i with i|i <;> simp [membershipRows,Polyhedron.Row.eval,combination]
    · simpa [membershipRows,Polyhedron.Row.eval,ite_mul] using nw j

/-- A point outside the finitely generated cone admits a strict separator. -/
theorem separator_of_outside (A : Fin n → Fin m → K) (x : Fin n → K)
    (outside : ¬ generated A x) :
    ∃ D : Fin n → K, dot D x < 0 ∧ ∀ j, 0 ≤ ∑ i, D i*A i j := by
  obtain ⟨w,hn,hc,cols⟩ := (Polyhedron.farkas_coordinates _).1
    (fun h => outside ((feasible_iff_generated A x).1 h))
  let D := fun i => w (.inl (.inr i))-w (.inl (.inl i))
  refine ⟨D,?_,fun j => ?_⟩
  · simp [Fintype.sum_sum_type,membershipRows] at hc
    simp only [dot,D,sub_mul,Finset.sum_sub_distrib]; linarith
  · have c := cols j
    simp [Fintype.sum_sum_type,membershipRows,mul_ite] at c
    simp only [D,sub_mul,Finset.sum_sub_distrib]
    linarith [hn (.inr j)]

#print axioms separator_of_outside
end Overnight.Cone
