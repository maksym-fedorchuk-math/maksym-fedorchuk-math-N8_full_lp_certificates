import KeelBalance

/-! Explicit moves in the rational Picard presentation. Three pair relations
replace a cotangent coefficient with a rooted pair sum. A difference of two
rooted sums and every finite linear combination of such differences therefore
leaves the divisor class unchanged. -/
namespace KeelBalance
open Finset
variable {A I B : Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A] [DecidableEq I]

def pairIndicator (side : B → I → Bool) (t i j : I) (b : B) : A :=
  if side b i ≠ side b t ∧ side b j ≠ side b t then 1 else 0

def rootShift (side : B → I → Bool) (f : Coeff I B A) (c : A) (t i j : I) : Coeff I B A :=
  (fun x => f.1 x + if x=t then c else 0, fun b => f.2 b - pairIndicator side t i j b * c)

theorem rootShift_equiv (side : B → I → Bool) (f : Coeff I B A) (c : A)
    {t i j : I} (hi : t ≠ i) (hj : t ≠ j) (hij : i ≠ j) :
    Quot.mk (Relation side) f = Quot.mk _ (rootShift side f c t i j) := by
  let f₁ := addKeel side f (c/2) t i
  let f₂ := addKeel side f₁ (c/2) t j
  have move : addKeel side f₂ (-(c/2)) i j = rootShift side f c t i j := by
    apply Prod.ext
    · funext x
      by_cases ht : x=t <;> by_cases hxi : x=i <;> by_cases hxj : x=j <;>
        simp [addKeel,rootShift,f₂,f₁,ht,hxi,hxj,hi,hi.symm,hj,hj.symm,hij,hij.symm] <;> ring
    · funext b
      cases ht : side b t <;> cases hxi : side b i <;> cases hxj : side b j <;>
        simp [addKeel,rootShift,f₂,f₁,ht,hxi,hxj,pairIndicator] <;> ring
  rw [←move]
  exact (Quot.sound (Relation.step f (c/2) t i hi)).trans
    ((Quot.sound (Relation.step f₁ (c/2) t j hj)).trans
       (Quot.sound (Relation.step f₂ (-(c/2)) i j hij)))

def boundaryShift (f : Coeff I B A) (row : B → A) (c : A) : Coeff I B A :=
  (f.1,fun b => f.2 b + row b*c)

theorem pairDifference_equiv (side : B → I → Bool) (f : Coeff I B A) (c : A)
    {t i j u v : I} (hi : t ≠ i) (hj : t ≠ j) (hij : i ≠ j)
    (hu : t ≠ u) (hv : t ≠ v) (huv : u ≠ v) :
    Quot.mk (Relation side) f = Quot.mk _ (boundaryShift f
      (fun b => pairIndicator side t i j b - pairIndicator side t u v b) c) := by
  let g := rootShift side f (-c) t i j
  have moves := (rootShift_equiv side f (-c) hi hj hij).trans
    (rootShift_equiv side g c hu hv huv)
  apply moves.trans
  apply congrArg
  apply Prod.ext
  · funext x
    by_cases ht : x=t <;> simp [rootShift,boundaryShift,g,ht]
  · funext b
    dsimp [rootShift,boundaryShift,g]
    ring

omit [LinearOrder A] [IsStrictOrderedRing A] in
/-- One valid move for each row gives the full span inside the relation space. -/
theorem sum_of_moves {X : Type*} [DecidableEq X] (side : B → I → Bool) (rows : X → B → A)
    (valid : ∀ x (f : Coeff I B A) c,
      Quot.mk (Relation side) f = Quot.mk _ (boundaryShift f (rows x) c))
    (coeff : X → A) (s : Finset X) (f : Coeff I B A) :
    Quot.mk (Relation side) f = Quot.mk _ (f.1,fun b => f.2 b + ∑ x ∈ s, rows x b*coeff x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s hs ih =>
    apply ih.trans
    apply (valid e _ (coeff e)).trans
    apply congrArg
    apply Prod.ext
    · rfl
    · funext b
      simp [boundaryShift,hs,add_comm,add_left_comm]

#print axioms rootShift_equiv
#print axioms pairDifference_equiv
#print axioms sum_of_moves
end KeelBalance
