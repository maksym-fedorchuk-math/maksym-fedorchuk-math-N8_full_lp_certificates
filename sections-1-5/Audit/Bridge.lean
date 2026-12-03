import Audit.Attaching

/-! Theorem 4.2 and Theorem 1.1 relative to the standard geometric
interpretation of the explicit four-branch pairings. All the geometric
inputs are fields of an explicit parameter, not global axioms. -/
namespace Audit.Bridge
open Attaching

def target {m : ℕ} (w : Fin m → ℤ) (last : ℤ) :=
  ((∑ i, w i) + last).toNat

structure Geometry where
  Div : ℕ → Type
  FNef : {n : ℕ} → Div n → Prop
  Nef : {n : ℕ} → Div n → Prop
  Symmetric : {n : ℕ} → Div n → Prop
  coefficients {m : ℕ} : Div (m+1) → Finset (Fin m) → ℚ
  represent {m : ℕ} (D : Div (m+1)) (h : FNef D) :
    coefficients D ∅ = 0 ∧ SetFNef (coefficients D)
  pull {m : ℕ} (w : Fin m → ℤ) (last : ℤ) : Div (target w last) → Div (m+1)
  cyclic (n N : ℕ) (F : ℤ → ℚ) : Div n
  symmetric_cyclic (n N : ℕ) (F : ℤ → ℚ) : Symmetric (cyclic n N F)
  fnef_cyclic (n N : ℕ) (hN : 0 < N) (hd : (N : ℤ) ∣ (n : ℤ)) (F : ℤ → ℚ)
    (zero : F 0 = 0) (even : ∀ x, F (-x) = F x)
    (period : ∀ x y, x ≡ y [ZMOD (N : ℤ)] → F x = F y)
    (fnef : ∀ x y z, 0 ≤ pairing F x y z) : FNef (cyclic n N F)
  /-- Attaching intersection formula and determination of divisor classes by
  their F-curve intersections. Only genuine four-branch partitions occur. -/
  pull_eq_of_pairings {m : ℕ} (D : Div (m+1)) (w : Fin m → ℤ) (last : ℤ)
    (wpos : ∀ i, 0 < w i) (lpos : 0 < last) (N : ℕ) (hN : 0 < N)
    (hd : (N : ℤ) ∣ ((target w last : ℕ) : ℤ)) (F : ℤ → ℚ)
    (zero : F 0 = 0) (even : ∀ x, F (-x) = F x)
    (period : ∀ x y, x ≡ y [ZMOD (N : ℤ)] → F x = F y)
    (heq : ∀ A B C : Finset (Fin m), A.Nonempty → B.Nonempty → C.Nonempty →
      Disjoint A B → Disjoint A C → Disjoint B C →
      pairing F (branch w A) (branch w B) (branch w C) = setPair (coefficients D) A B C) :
      pull w last (cyclic (target w last) N F) = D
  pull_nef {m : ℕ} (w : Fin m → ℤ) (last : ℤ) (wpos : ∀ i, 0 < w i) (lpos : 0 < last)
    (D : Div (target w last)) (h : Nef D) : Nef (pull w last D)

/-- The construction yields a symmetric F-nef divisor on a larger labeled space. -/
theorem attaching_theorem (g : Geometry) {m : ℕ} (D : g.Div (m+1)) (hD : g.FNef D) :
    ∃ (w : Fin m → ℤ) (last : ℤ) (D' : g.Div (target w last)),
      (∀ i, 0 < w i) ∧ 0 < last ∧ g.Symmetric D' ∧ g.FNef D' ∧ g.pull w last D' = D := by
  obtain ⟨h0, hf⟩ := g.represent D hD
  obtain ⟨N,w,last,F,hN,hw,hl,hd,z,e,p,f,eq⟩ := symmetric_extension (g.coefficients D) h0 hf
  have hn : 0 ≤ (∑ i, w i) + last :=
    add_nonneg (Finset.sum_nonneg fun i _ => (hw i).le) hl.le
  have hdt : (N : ℤ) ∣ ((target w last : ℕ) : ℤ) := by
    simpa [target, Int.toNat_of_nonneg hn] using hd
  exact ⟨w,last,_,hw,hl,g.symmetric_cyclic _ _ _,g.fnef_cyclic _ _ hN hdt _ z e p f,
    g.pull_eq_of_pairings D _ _ hw hl N hN hdt F z e p (fun A B C _ _ _ => eq A B C)⟩

/-- Stated on the stable range m+1 ≥ 4. -/
theorem symmetric_iff_general (g : Geometry) :
    (∀ n, 4 ≤ n → ∀ D : g.Div n, g.FNef D → g.Nef D) ↔
    (∀ n, 4 ≤ n → ∀ D : g.Div n, g.Symmetric D → g.FNef D → g.Nef D) := by
  constructor
  · exact fun h n hn D _ hf => h n hn D hf
  · intro h n hn
    cases n with
    | zero => omega
    | succ m =>
      intro D hf
      obtain ⟨w,last,D',hw,hl,sy,fn,eq⟩ := attaching_theorem g D hf
      have hs : (m : ℤ) ≤ ∑ i, w i := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
            (f := fun _ => (1:ℤ)) (g := w) (by intro i hi; change 1 ≤ w i; have := hw i; omega)
      have ht : 4 ≤ target w last := by unfold target; omega
      rw [← eq]
      exact g.pull_nef _ _ hw hl _ (h _ ht D' sy fn)

end Audit.Bridge
