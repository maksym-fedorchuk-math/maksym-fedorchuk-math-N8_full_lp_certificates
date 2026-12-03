import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Basic

/-! Pointed one-element extensions, transport to a stored deletion
representative, and the stabilizer torsor used by the finite orbit replay. -/
namespace OrbitAtlas
variable {I : Type*} [DecidableEq I] (G : Subgroup (Equiv.Perm I))
abbrev Cell (I : Type*) := Finset I

def Sends (g : Equiv.Perm I) (s t : Cell I) := ∀ i, i ∈ s ↔ g i ∈ t

omit [DecidableEq I] in
theorem Sends.mul {g h : Equiv.Perm I} {a b c : Cell I} (h₁ : Sends g a b)
    (h₂ : Sends h b c) : Sends (h*g) a c := fun i => (h₁ i).trans (h₂ (g i))
omit [DecidableEq I] in
theorem Sends.inv {g : Equiv.Perm I} {a b : Cell I} (h : Sends g a b) : Sends g⁻¹ b a := by
  intro i
  simpa using (h (g.symm i)).symm

theorem Sends.insert {g : Equiv.Perm I} {a b : Cell I} (h : Sends g a b) (i : I) :
    Sends g (insert i a) (insert (g i) b) := by
  intro j
  simp [Finset.mem_insert, h j]

theorem Sends.erase {g : Equiv.Perm I} {a b : Cell I} (h : Sends g a b) (i : I) :
    Sends g (a.erase i) (b.erase (g i)) := by
  intro j
  simp [Finset.mem_erase, h j]

/-- Enumerating all deletions of a representative gives every incidence
into its orbit. The added label is excluded from its parent. -/
theorem child_iff_pointed (D P : Cell I) {d : I} (hd : d ∉ D) :
    (∃ g : G, Sends g.1 (insert d D) P) ↔
    ∃ p ∈ P, ∃ g : G, Sends g.1 D (P.erase p) ∧ g.1 d = p := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g.1 d, (h d).mp (Finset.mem_insert_self ..), g, ?_, rfl⟩
    simpa [Finset.erase_insert hd] using h.erase d
  · rintro ⟨p,hp,g,h,rfl⟩
    exact ⟨g, by simpa [Finset.insert_erase hp] using h.insert d⟩

omit [DecidableEq I] in
/-- For two pointed extensions with deletions transported to a common
representative H, all possible images of the added label are obtained from
the full stabilizer of H. -/
theorem stabilizer_lookup (D E H : Cell I) (d e : I)
    (u v : G) (hu : Sends u.1 D H) (hv : Sends v.1 E H) :
    (∃ g : G, Sends g.1 D E ∧ g.1 d = e) ↔
    ∃ s : G, Sends s.1 H H ∧ s.1 (u.1 d) = v.1 e := by
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨v*g*u⁻¹, ?_, ?_⟩
    · exact (hu.inv).mul (hg.mul hv)
    · simpa [Equiv.Perm.mul_apply] using congrArg v.1 he
  · rintro ⟨s,hs,he⟩
    refine ⟨v⁻¹*s*u, ?_, ?_⟩
    · exact hu.mul (hs.mul hv.inv)
    · simpa [Equiv.Perm.mul_apply] using congrArg v.1.symm he

def Transport (G : Subgroup (Equiv.Perm I)) (D E : Cell I) (d e : I) :=
  {g : G // Sends g.1 D E ∧ g.1 d = e}

/-- This bijection justifies the cardinality test for proposed stabilizers.
Apply it to each possible image of a distinguished member of a cell. -/
def pointedEquiv (D E H : Cell I) (d e : I) (u v : G)
    (hu : Sends u.1 D H) (hv : Sends v.1 E H) :
    Transport G D E d e ≃ Transport G H H (u.1 d) (v.1 e) where
  toFun g := ⟨v*g.1*u⁻¹, by
    constructor
    · exact hu.inv.mul (g.2.1.mul hv)
    · simpa [Equiv.Perm.mul_apply] using congrArg v.1 g.2.2⟩
  invFun s := ⟨v⁻¹*s.1*u, by
    constructor
    · exact hu.mul (s.2.1.mul hv.inv)
    · simpa [Equiv.Perm.mul_apply] using congrArg v.1.symm s.2.2⟩
  left_inv g := by apply Subtype.ext; simp [mul_assoc]
  right_inv s := by apply Subtype.ext; simp [mul_assoc]

/-- Split the stabilizer of P by the image of a distinguished member p.
Together with pointedEquiv this counts the full stabilizer from known facet
stabilizers and checked transporters. -/
def stabilizerEquiv (P : Cell I) (p : I) (hp : p ∈ P) :
    {g : G // Sends g.1 P P} ≃
    (Σ e : {i // i ∈ P}, Transport G (P.erase p) (P.erase e.1) p e.1) where
  toFun g := ⟨⟨g.1.1 p, (g.2 p).mp hp⟩, g.1, g.2.erase p, rfl⟩
  invFun e := ⟨e.2.1, by
    have h := e.2.2.1.insert p
    rw [e.2.2.2, Finset.insert_erase hp, Finset.insert_erase e.1.2] at h
    exact h⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨e,he⟩,g,hg,eq⟩
    change g.1 p = e at eq
    subst e
    rfl

#print axioms child_iff_pointed
#print axioms stabilizer_lookup
#print axioms pointedEquiv
#print axioms stabilizerEquiv
end OrbitAtlas
