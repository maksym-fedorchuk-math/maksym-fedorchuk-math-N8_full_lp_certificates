import Audit.Pullback
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

/-! The full four-branch pairing statement needed for Claim 4.4. The integer
weights and period are constructed. No geometry of moduli spaces is assumed
in this theorem; `pullback_pairings` gives its interpretation after the usual
geometric intersection and attaching identities are supplied. -/
namespace Audit.Attaching
open Audit
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def branch (w : ι → ℤ) (S : Finset ι) : ℤ := ∑ i ∈ S, w i

def setPair (f : Finset ι → ℚ) (A B C : Finset ι) : ℚ :=
  f A + f B + f C + f (A ∪ B ∪ C) - f (A ∪ B) - f (A ∪ C) - f (B ∪ C)

theorem weights (p : ι → ℕ) (hp : ∀ i, 1 < p i)
    (cop : ∀ i j, i < j → (p i).Coprime (p j)) :
    ∃ w : ι → ℤ, (∀ i, 0 < w i) ∧
    (∀ i, coords p (w i) i ≠ 0) ∧
    ∀ i j, j ≠ i → coords p (w j) i = 0 := by
  classical
  let a (j i : ι) : ℕ := if j = i then 1 else 0
  have hne : ∀ i ∈ (Finset.univ : Finset ι), p i ≠ 0 := fun i _ => by have := hp i; omega
  have hc : Set.Pairwise (↑(Finset.univ : Finset ι)) (fun i j => (p i).Coprime (p j)) := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact cop i j h
    · exact (cop j i h).symm
  let u (j : ι) := Nat.chineseRemainderOfFinset (a j) p Finset.univ hne hc
  have hu (j i : ι) : (((u j).val : ℕ) : ZMod (p i)) = (a j i : ZMod (p i)) :=
    (ZMod.natCast_eq_natCast_iff ..).2 ((u j).property i (Finset.mem_univ i))
  have h1 (i : ι) : NeZero (p i) := ⟨hne i (Finset.mem_univ i)⟩
  have hn1 (i : ι) : Fact (1 < p i) := ⟨hp i⟩
  have nz (i : ι) : ((u i).val : ZMod (p i)) ≠ 0 := by
    rw [hu]; simp [a]
  refine ⟨fun i => ((u i).val : ℤ), ?_, ?_, ?_⟩
  · intro i
    have : (u i).val ≠ 0 := by intro eq; apply nz i; simp [eq]
    change (0:ℤ) < ((u i).val : ℤ)
    exact_mod_cast Nat.pos_of_ne_zero this
  · intro i
    simpa [coords] using nz i
  · intro i j h
    simpa [coords,a,h] using hu j i

theorem pullback_pairings (p : ι → ℕ) (hp : ∀ i, 1 < p i)
    (cop : ∀ i j, i < j → (p i).Coprime (p j)) (f : Finset ι → ℚ) (w : ι → ℤ)
    (diag : ∀ i, coords p (w i) i ≠ 0)
    (off : ∀ i j, j ≠ i → coords p (w j) i = 0)
    (A B C : Finset ι) (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    pairing (lifted p f) (branch w A) (branch w B) (branch w C) = setPair f A B C ∧
    pairing (supertotal p) (branch w A) (branch w B) (branch w C) = 0 := by
  classical
  have supp (D : Finset ι) : coordSupport (coords p (branch w D)) = D :=
    crt_subset_support p w diag off D
  have add (D E : Finset ι) (dj : Disjoint D E) : branch w D + branch w E = branch w (D ∪ E) :=
    (Finset.sum_union dj).symm
  constructor
  · simp only [pairing,add A B ab,add A C ac,add B C bc,add (A ∪ B) C (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),lifted,supp,setPair]
  · apply supertotal_disjoint p hp cop
    intro i
    have z (D : Finset ι) : ¬ (p i : ℤ) ∣ branch w D ↔ i ∈ D := by
      calc
        _ ↔ i ∈ coordSupport (coords p (branch w D)) := by simp [coordSupport,coords,ZMod.intCast_zmod_eq_zero_iff_dvd]
        _ ↔ i ∈ D := by rw [supp D]
    have hab : i ∈ A → i ∉ B := fun hi => Finset.disjoint_left.mp ab hi
    have hac : i ∈ A → i ∉ C := fun hi => Finset.disjoint_left.mp ac hi
    have hbc : i ∈ B → i ∉ C := fun hi => Finset.disjoint_left.mp bc hi
    intro r hr s hs rn sn
    fin_cases r <;> fin_cases s <;> simp_all [nonzeroColumn,entries,z]

/-- Positive sizes for all marked branches, a positive modulus dividing the
total number of marks, and a single even F-nef periodic function reproducing
all four-branch pairings of the original set function. -/
theorem symmetric_extension {n : ℕ} (f : Finset (Fin n) → ℚ)
    (f0 : f ∅ = 0) (hf : SetFNef f) :
    ∃ (N : ℕ) (w : Fin n → ℤ) (last : ℤ) (F : ℤ → ℚ),
      0 < N ∧ (∀ i, 0 < w i) ∧ 0 < last ∧ (N : ℤ) ∣ (∑ i, w i) + last ∧
      F 0 = 0 ∧ (∀ x, F (-x) = F x) ∧
      (∀ x y, x ≡ y [ZMOD (N : ℤ)] → F x = F y) ∧
      (∀ x y z, 0 ≤ pairing F x y z) ∧
      ∀ A B C : Finset (Fin n), Disjoint A B → Disjoint A C → Disjoint B C →
        pairing F (branch w A) (branch w B) (branch w C) = setPair f A B C := by
  classical
  let p (i : Fin n) := Nat.nth Nat.Prime i.val
  have prime (i : Fin n) : Nat.Prime (p i) := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
  have hp (i : Fin n) : 1 < p i := (prime i).one_lt
  have cop (i j : Fin n) (h : i < j) : (p i).Coprime (p j) := by
    apply (Nat.coprime_primes (prime i) (prime j)).2
    intro eq
    have h' := Nat.nth_injective Nat.infinite_setOf_prime eq
    exact (ne_of_lt h) (Fin.ext h')
  obtain ⟨w,wpos,diag,off⟩ := weights p hp cop
  obtain ⟨c,_,hc⟩ := cyclic_extension p hp cop f f0 hf
  let N := ∏ i, p i
  have hn : 0 < N := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (prime i).ne_zero))
  let totalSize := ∑ i, w i
  let last := (N:ℤ) - totalSize % (N:ℤ)
  have hn' : 0 < (N:ℤ) := by exact_mod_cast hn
  have hlast : 0 < last := sub_pos.mpr (Int.emod_lt_of_pos _ hn')
  have hdiv : (N:ℤ) ∣ totalSize + last := by
    refine ⟨totalSize / (N:ℤ) + 1, ?_⟩
    have e := Int.emod_add_ediv totalSize (N:ℤ)
    dsimp only [last]; linarith [mul_add (N:ℤ) (totalSize / (N:ℤ)) 1]
  obtain ⟨zero,even,periodic,pos⟩ := hc c le_rfl
  refine ⟨N,w,last,_,hn,wpos,hlast,hdiv,zero,even,periodic,pos,?_⟩
  intro A B C ab ac bc
  obtain ⟨lift,st⟩ := pullback_pairings p hp cop f w diag off A B C ab ac bc
  rw [pairing_linear,lift]
  have hcast : pairing (fun x => (supertotal p x : ℚ)) (branch w A) (branch w B) (branch w C) = 0 := by
    simpa [pairing] using congrArg (fun v : ℤ => (v : ℚ)) st
  rw [hcast]; ring

#print axioms symmetric_extension
end Audit.Attaching
