import Audit.Ascent
import Mathlib.Data.Finset.Option
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The graph construction of Lemma 5.3 on actual finite vertex sets.
The merged vertex is none. The two split vertices are some none and none. -/
namespace Audit.GraphTails
open Finset Audit.Ascent
variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]

def pack (C : Finset I) (b : Bool) : Finset (Option I) :=
  if b then insert none (C.map Function.Embedding.some) else C.map Function.Embedding.some

omit [Fintype I] in
@[simp] theorem mem_pack_some (i : I) (C : Finset I) (b : Bool) :
    some i ∈ pack C b ↔ i ∈ C := by cases b <;> simp [pack]
omit [Fintype I] in
@[simp] theorem mem_pack_none (C : Finset I) (b : Bool) : none ∈ pack C b ↔ b = true := by
  cases b <;> simp [pack]

theorem all_packed (S : Finset (Option I)) : ∃ C b, S = pack C b := by
  refine ⟨S.eraseNone,decide (none ∈ S),?_⟩
  ext i
  cases i <;> simp

@[simp] theorem compl_pack (C : Finset I) (b : Bool) : (pack C b)ᶜ = pack Cᶜ (!b) := by
  ext i
  cases i <;> cases b <;> simp

omit [Fintype I] in
@[simp] theorem card_pack (C : Finset I) (b : Bool) :
    (pack C b).card = C.card + b.toNat := by cases b <;> simp [pack]

omit [Fintype I] in
theorem sum_pack {A : Type*} [AddCommMonoid A] (f : Option I → A) (C : Finset I) (b : Bool) :
    (∑ i ∈ pack C b, f i) = (∑ i ∈ C, f (some i)) + if b then f none else 0 := by
  cases b <;> simp [pack,Finset.sum_map,add_comm]

def Symm {J : Type*} (w : J → J → ℚ) := ∀ i j, w i j = w j i

def addVertex (w : I → I → ℚ) (t : I → ℚ) : Option I → Option I → ℚ
  | some i, some j => w i j
  | none, some i | some i, none => t i
  | none, none => 0

omit [Fintype I] [DecidableEq I] in
theorem addVertex_symm (w : I → I → ℚ) (hw : Symm w) (t : I → ℚ) :
    Symm (addVertex w t) := by
  rintro (i|i) (j|j) <;> simp [addVertex]
  exact hw _ _

theorem cross_pack (u : Option I → Option I → ℚ) (hu : Symm u) (C : Finset I) (b : Bool) :
    cross u (pack C b) =
      cross (fun i j => u (some i) (some j)) C + incident (fun i => u none (some i)) C b := by
  unfold cross
  rw [compl_pack,sum_pack]
  simp_rw [sum_pack]
  cases b <;> simp [incident,Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hu _ _

theorem mass_pack (v : I → G) (x : G) (C : Finset I) (b : Bool) :
    mass (Option.elim' x v) (pack C b) = mass v C + if b then x else 0 := by
  simp [mass,sum_pack]

/-- A graph certificate consists of signed rational symmetric weights, cut
lower bounds and equalities at all singleton cuts. -/
def certifies (f : G → ℚ) (v : I → G) (w : I → I → ℚ) :=
  Symm w ∧ (∀ C, f (mass v C) ≤ cross w C) ∧
  (∀ C : Finset I, C.card = 1 → f (mass v C) = cross w C)

private theorem incident_div (t : I → ℚ) (C : Finset I) (b : Bool) :
    incident (fun i => t i / 2) C b = incident t C b / 2 := by
  cases b <;> simp [incident,div_eq_mul_inv,Finset.sum_mul]

private theorem twin_incident (t : I → ℚ) (h : ℚ) (C : Finset I) (b d : Bool) :
    incident (Option.elim' h (fun i => t i / 2)) (pack C b) d =
      incident t C d / 2 + if b=d then 0 else h := by
  cases b <;> cases d <;> simp [incident,sum_pack,div_eq_mul_inv,Finset.sum_mul]

def splitGraph (w : I → I → ℚ) (t : I → ℚ) (h : ℚ) :=
  addVertex (addVertex w (fun i => t i/2)) (Option.elim' h (fun i => t i/2))

theorem splitGraph_cut (w : I → I → ℚ) (hw : Symm w) (t : I → ℚ) (h : ℚ)
    (C : Finset I) (b d : Bool) :
    cross (splitGraph w t h) (pack (pack C b) d) = newCut w t h C b d := by
  unfold splitGraph
  rw [cross_pack _ (addVertex_symm _ (addVertex_symm _ hw _) _) ]
  change cross (addVertex w (fun i => t i/2)) (pack C b) +
    incident (Option.elim' h (fun i => t i/2)) (pack C b) d = _
  rw [cross_pack _ (addVertex_symm _ hw _),twin_incident]
  change cross w C + incident (fun i => t i/2) C b + _ = _
  rw [incident_div]
  unfold newCut
  ring

/-- Existence of an actual weight on the two-twin graph follows from the
actual merged graph for every choice of ordinary vertices and their masses. -/
theorem ascent {f : G → ℚ} (even : ∀ x, f (-x) = f x) (hne : GroupFNef f)
    (v : I → G) (a : G) :
    (∃ w, certifies f (Option.elim' (a+a) v) w) →
    ∃ w, certifies f (Option.elim' a (Option.elim' a v)) w := by
  rintro ⟨u,hu,bounds,ones⟩
  let w := fun i j => u (some i) (some j)
  let t := fun i => u none (some i)
  have hw : Symm w := fun i j => hu (some i) (some j)
  have oldB : ∀ C b, f (oldMass v a C b) ≤ oldCut w t C b := by
    intro C b
    simpa [oldMass,oldCut,mass_pack,cross_pack _ hu,w,t] using bounds (pack C b)
  have oldS : ∀ C b, C.card + b.toNat = 1 → f (oldMass v a C b) = oldCut w t C b := by
    intro C b hc
    simpa [oldMass,oldCut,mass_pack,cross_pack _ hu,w,t] using ones (pack C b) (by simpa using hc)
  obtain ⟨nb,ns⟩ := split_preserves f even hne w t v a oldB oldS
  refine ⟨splitGraph w t (f a - f (a+a) / 2),addVertex_symm _ (addVertex_symm _ hw _) _,?_,?_⟩
  · intro P
    obtain ⟨D,d,rfl⟩ := all_packed P
    obtain ⟨C,b,rfl⟩ := all_packed D
    simpa [newMass,mass_pack,splitGraph_cut w hw] using nb C b d
  · intro P
    obtain ⟨D,d,rfl⟩ := all_packed P
    obtain ⟨C,b,rfl⟩ := all_packed D
    intro hs
    simpa [newMass,mass_pack,splitGraph_cut w hw] using ns C b d (by simpa using hs)

#print axioms ascent
end Audit.GraphTails
