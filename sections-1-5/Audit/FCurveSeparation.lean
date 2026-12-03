import Audit.Attaching
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-! Section 2.3. Fix the excluded marking, so that the other markings form the
finite type `I`. Coefficient functions on its subsets are extended by zero on
the empty set. The fourth branch contains the excluded marking. -/
namespace Audit.FCurveSeparation
open Finset Attaching

variable {I : Type} [Fintype I] [LinearOrder I]

/-- For a singleton or a pair, this is the paper's function Kᵢ or Kᵢⱼ. -/
def keelIndicator (T S : Finset I) : ℚ := if T ⊆ S then 1 else 0

def keelRelations (I : Type) [Fintype I] [LinearOrder I] :
    Submodule ℚ (Finset I → ℚ) :=
  Submodule.span ℚ {f | ∃ T : Finset I, (T.card = 1 ∨ T.card = 2) ∧ f = keelIndicator T}

def Vanishes (f : Finset I → ℚ) : Prop :=
  ∀ A B C : Finset I, A.Nonempty → B.Nonempty → C.Nonempty →
    Disjoint A B → Disjoint A C → Disjoint B C → setPair f A B C = 0

private def nullSpace : Submodule ℚ (Finset I → ℚ) where
  carrier := {f | f ∅ = 0 ∧ Vanishes f}
  zero_mem' := ⟨rfl, by intro A B C _ _ _ _ _ _; simp [setPair]⟩
  add_mem' := by
    rintro f g ⟨f0, hf⟩ ⟨g0, hg⟩
    refine ⟨by simp [f0, g0], ?_⟩
    intro A B C a b c ab ac bc
    have F := hf A B C a b c ab ac bc
    have G := hg A B C a b c ab ac bc
    simp only [setPair, Pi.add_apply] at F G ⊢
    linarith
  smul_mem' := by
    rintro k f ⟨f0, hf⟩
    refine ⟨by simp [f0], ?_⟩
    intro A B C a b c ab ac bc
    have H := congrArg (k * ·) (hf A B C a b c ab ac bc)
    simp only [setPair, Pi.smul_apply, smul_eq_mul, mul_zero, mul_add, mul_sub] at H ⊢
    exact H

omit [Fintype I] in
private theorem misses_one {T A B C : Finset I} (size : T.card ≤ 2)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    Disjoint T A ∨ Disjoint T B ∨ Disjoint T C := by
  by_contra! h
  obtain ⟨a, ha, aA⟩ := not_disjoint_iff.mp h.1
  obtain ⟨b, hb, bB⟩ := not_disjoint_iff.mp h.2.1
  obtain ⟨c, hc, cC⟩ := not_disjoint_iff.mp h.2.2
  have nab : a ≠ b := fun e => disjoint_left.mp ab aA (e ▸ bB)
  have nac : a ≠ c := fun e => disjoint_left.mp ac aA (e ▸ cC)
  have nbc : b ≠ c := fun e => disjoint_left.mp bc bB (e ▸ cC)
  have sub : ({a, b, c} : Finset I) ⊆ T := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have H := card_le_card sub
  simp [nab, nac, nbc] at H
  omega

omit [Fintype I] in
private theorem indicator_ignores {T C : Finset I} (miss : Disjoint T C) (S : Finset I) :
    keelIndicator T (S ∪ C) = keelIndicator T S := by
  have iff : T ⊆ S ∪ C ↔ T ⊆ S := by
    refine ⟨fun h i hi => (mem_union.mp (h hi)).resolve_right (disjoint_left.mp miss hi), ?_⟩
    exact fun h => h.trans subset_union_left
  simp [keelIndicator, iff]

omit [Fintype I] in
private theorem indicator_vanishes_last {T C : Finset I} (size : 0 < T.card)
    (miss : Disjoint T C) (A B : Finset I) : setPair (keelIndicator T) A B C = 0 := by
  obtain ⟨i, hi⟩ := card_pos.mp size
  have neg : ¬ T ⊆ C := fun h => disjoint_left.mp miss hi (h hi)
  simp only [setPair, indicator_ignores miss]
  simp [keelIndicator, neg]

private theorem relations_le_null : keelRelations I ≤ nullSpace := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T, size, rfl⟩
  have pos : 0 < T.card := by omega
  have ne := (card_pos.mp pos).ne_empty
  refine ⟨by simp [keelIndicator, ne], ?_⟩
  intro A B C _ _ _ ab ac bc
  rcases misses_one (by omega : T.card ≤ 2) ab ac bc with miss | miss | miss
  · have H := indicator_vanishes_last pos miss B C
    simp only [setPair] at H ⊢
    rw [show A ∪ B ∪ C = B ∪ C ∪ A by ac_rfl, union_comm A B, union_comm A C]
    linarith
  · have H := indicator_vanishes_last pos miss A C
    simp only [setPair] at H ⊢
    rw [show A ∪ B ∪ C = A ∪ C ∪ B by ac_rfl, union_comm B C]
    linarith
  · exact indicator_vanishes_last pos miss A B

/-- Subtracting the singleton layer and then the pair layer normalizes every
representative to vanish on subsets of cardinality at most two. -/
private def layer (k : ℕ) (f : Finset I → ℚ) : Finset I → ℚ :=
  ∑ T ∈ (univ : Finset I).powersetCard k, f T • keelIndicator T

private theorem layer_mem (k : ℕ) (hk : k = 1 ∨ k = 2) (f : Finset I → ℚ) :
    layer k f ∈ keelRelations I := by
  apply Submodule.sum_mem
  intro T hT
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨T, (mem_powersetCard.mp hT).2.symm ▸ hk, rfl⟩

private theorem layer_exact (f : Finset I → ℚ) (S : Finset I) :
    layer S.card f S = f S := by
  simp only [layer, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single S]
  · simp [keelIndicator]
  · intro T hT ne
    have no : ¬ T ⊆ S := fun h => ne (eq_of_subset_of_card_le h (mem_powersetCard.mp hT).2.ge)
    simp [keelIndicator, no]
  · simp

private theorem layer_below (f : Finset I → ℚ) {k : ℕ} {S : Finset I} (h : S.card < k) :
    layer k f S = 0 := by
  simp only [layer, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_eq_zero
  intro T hT
  have ct := (mem_powersetCard.mp hT).2
  have no : ¬ T ⊆ S := fun sub => by have := card_le_card sub; omega
  simp [keelIndicator, no]

omit [Fintype I] in
private theorem zero_of_small (f : Finset I → ℚ) (null : Vanishes f)
    (small : ∀ S : Finset I, S.card ≤ 2 → f S = 0) : f = 0 := by
  have go (d : ℕ) : ∀ S : Finset I, S.card = d → f S = 0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro S hd
      by_cases base : d ≤ 2
      · exact small S (hd ▸ base)
      obtain ⟨a, U, ha, rfl, cu⟩ := card_eq_succ.mp (show S.card = (d-1)+1 by omega)
      obtain ⟨b, R, hb, rfl, cr⟩ := card_eq_succ.mp (show U.card = (d-2)+1 by omega)
      have hab : a ≠ b := fun e => ha (by simp [e])
      have har : a ∉ R := fun h => ha (mem_insert_of_mem h)
      have P := null {a} {b} R (singleton_nonempty _) (singleton_nonempty _)
        (card_pos.mp (by omega)) (by simpa using hab.symm) (by simpa using har) (by simpa using hb)
      have single (i : I) (T : Finset I) : {i} ∪ T = insert i T := by ext; simp
      simp only [setPair, insert_union, single] at P
      have H₁ := small {a} (by simp)
      have H₂ := small {b} (by simp)
      have H₃ := small {a,b} card_le_two
      have HR := ih R.card (by omega) R rfl
      have HA := ih (insert a R).card (by rw [card_insert_of_not_mem har]; omega) _ rfl
      have HB := ih (insert b R).card (by rw [card_insert_of_not_mem hb]; omega) _ rfl
      linarith
  exact funext fun S => go S.card S rfl

/-- The joint kernel of the genuine four-part pairings, on normalized
coefficient functions, is precisely the span of the rooted Keel relations. -/
theorem mem_keelRelations_iff (f : Finset I → ℚ) :
    f ∈ keelRelations I ↔ f ∅ = 0 ∧ Vanishes f := by
  refine ⟨fun hf => relations_le_null hf, ?_⟩
  rintro ⟨f0, hf⟩
  let g := f - layer 1 f
  let h := g - layer 2 g
  have l₁ := layer_mem 1 (Or.inl rfl) f
  have l₂ := layer_mem 2 (Or.inr rfl) g
  have hg : g ∈ nullSpace := nullSpace.sub_mem ⟨f0, hf⟩ (relations_le_null l₁)
  have hh : h ∈ nullSpace := nullSpace.sub_mem hg (relations_le_null l₂)
  have zero : h = 0 := by
    apply zero_of_small h hh.2
    intro S hs
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with c | c | c
    · exact card_eq_zero.mp c ▸ hh.1
    · have L := layer_exact f S
      rw [c] at L
      simp [h, g, layer_below g (show S.card < 2 by omega), L]
    · have L := layer_exact g S
      rw [c] at L
      simp [h, L]
  have eq : f = layer 2 g + layer 1 f := by
    change (f - layer 1 f) - layer 2 g = 0 at zero
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp zero)
  exact eq ▸ (keelRelations I).add_mem l₂ l₁

/-- Equality in the rational rooted coefficient presentation can be tested on
four-part pairings alone. The empty coefficient is fixed by normalization. -/
theorem class_eq_iff_pairings (f g : Finset I → ℚ) (f0 : f ∅ = 0) (g0 : g ∅ = 0) :
    (keelRelations I).mkQ f = (keelRelations I).mkQ g ↔
      ∀ A B C : Finset I, A.Nonempty → B.Nonempty → C.Nonempty →
        Disjoint A B → Disjoint A C → Disjoint B C → setPair f A B C = setPair g A B C := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_keelRelations_iff]
  have atZero : (f - g) ∅ = 0 := by simp [f0, g0]
  rw [and_iff_right atZero]
  unfold Vanishes
  have diff (A B C : Finset I) :
      setPair (f - g) A B C = setPair f A B C - setPair g A B C := by
    simp only [setPair, Pi.sub_apply]
    ring
  simp only [diff, sub_eq_zero]

omit [Fintype I] in
private theorem setPair_branch (w : I → ℤ) (F : ℤ → ℚ) (A B C : Finset I)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    setPair (fun S => F (branch w S)) A B C = pairing F (branch w A) (branch w B) (branch w C) := by
  simp only [setPair, pairing, branch, sum_union (disjoint_union_left.mpr ⟨ac, bc⟩),
    sum_union ab, sum_union ac, sum_union bc]

/-- Theorem 4.2 in rooted rational coefficients. The cyclic function on the
larger marking set has nonnegative four-part pairings. Its attaching
coefficient function represents the given class in the Keel quotient. -/
theorem symmetric_extension_class {m : ℕ} (f : Finset (Fin m) → ℚ)
    (f0 : f ∅ = 0) (hf : SetFNef f) :
    ∃ (N : ℕ) (w : Fin m → ℤ) (last : ℤ) (F : ℤ → ℚ),
      0 < N ∧ (∀ i, 0 < w i) ∧ 0 < last ∧ (N : ℤ) ∣ (∑ i, w i) + last ∧
      F 0 = 0 ∧ (∀ x, F (-x) = F x) ∧
      (∀ x y, x ≡ y [ZMOD (N : ℤ)] → F x = F y) ∧
      (∀ x y z, 0 ≤ pairing F x y z) ∧
      (keelRelations (Fin m)).mkQ (fun S => F (branch w S)) = (keelRelations (Fin m)).mkQ f := by
  obtain ⟨N, w, last, F, hN, hw, hl, hd, z, e, p, nonneg, eq⟩ := symmetric_extension f f0 hf
  refine ⟨N, w, last, F, hN, hw, hl, hd, z, e, p, nonneg, ?_⟩
  apply (class_eq_iff_pairings (fun S => F (branch w S)) f (by simpa [branch] using z) f0).2
  intro A B C _ _ _ ab ac bc
  exact (setPair_branch w F A B C ab ac bc).trans (eq A B C ab ac bc)

end Audit.FCurveSeparation
