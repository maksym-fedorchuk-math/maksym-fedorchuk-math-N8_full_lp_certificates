import Audit.Total
import Audit.Support
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace Audit

theorem total_congr {m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (m:ℤ)]) :
    total m a = total m b := by
  unfold total
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (quad m) (h.mul_left (k:ℤ)).eq

theorem total_even {m : ℕ} (hm : 1 < m) (x : ℤ) : total m (-x) = total m x := by
  simp [total,mul_neg,standard_even (by omega : 0 < (m:ℤ))]

private theorem total_at_zero (m : ℕ) : total m 0 = 0 := by simp [total,standard,quad]

private theorem pairing_mod {m : ℕ} {a b c x y z : ℤ}
    (h : a ≡ x [ZMOD (m:ℤ)]) (k : b ≡ y [ZMOD (m:ℤ)]) (l : c ≡ z [ZMOD (m:ℤ)]) :
    pairing (total m) a b c = pairing (total m) x y z := by
  unfold pairing
  rw [total_congr h,total_congr k,total_congr l,total_congr ((h.add k).add l),
      total_congr (h.add k),total_congr (h.add l),total_congr (k.add l)]

theorem total_zero_iff {m : ℕ} (hm : 1 < m) (a b c : ℤ) :
    pairing (total m) a b c = 0 ↔
    (m:ℤ) ∣ a ∨ (m:ℤ) ∣ b ∨ (m:ℤ) ∣ c ∨ (m:ℤ) ∣ (a+b+c) := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨ha,hb,hc,hd⟩ := hn
    have H := total_positive hm a b c (fun z => ha (Int.dvd_of_emod_eq_zero z))
      (fun z => hb (Int.dvd_of_emod_eq_zero z)) (fun z => hc (Int.dvd_of_emod_eq_zero z))
      (fun z => hd (Int.dvd_of_emod_eq_zero z))
    omega
  · rintro (h|h|h|h)
    · rw [pairing_mod h.modEq_zero_int (Int.ModEq.refl b) (Int.ModEq.refl c)]
      simp [pairing,total_at_zero]; ring
    · rw [pairing_mod (Int.ModEq.refl a) h.modEq_zero_int (Int.ModEq.refl c)]
      simp [pairing,total_at_zero]; ring
    · rw [pairing_mod (Int.ModEq.refl a) (Int.ModEq.refl b) h.modEq_zero_int]
      simp [pairing,total_at_zero]
    · have hc : c ≡ -(a+b) [ZMOD (m:ℤ)] := Int.modEq_iff_dvd.mpr (by
        rw [show -(a+b)-c = -(a+b+c) by ring]; exact Int.dvd_neg.mpr h)
      rw [pairing_mod (Int.ModEq.refl a) (Int.ModEq.refl b) hc]
      simp only [pairing,add_neg_cancel,total_at_zero,total_even hm,
        show a+ -(a+b) = -b by ring,show b+ -(a+b) = -a by ring]
      ring

def entries (a b c : ℤ) (r : Row) : ℤ :=
  match r.val with | 0 => a | 1 => b | 2 => c | _ => -(a+b+c)

private theorem total_zero_rows {m : ℕ} (hm : 1 < m) (a b c : ℤ) :
    pairing (total m) a b c = 0 ↔ ∃ r : Row, (m:ℤ) ∣ entries a b c r := by
  rw [total_zero_iff hm]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,Int.dvd_neg.mpr h⟩
  · rintro ⟨r,h⟩
    fin_cases r
    · exact Or.inl h
    · exact Or.inr (.inl h)
    · exact Or.inr (.inr (.inl h))
    · exact Or.inr (.inr (.inr (Int.dvd_neg.mp h)))

private theorem product_dvd {p q : ℕ} (h : p.Coprime q) (x : ℤ) :
    ((p*q : ℕ):ℤ) ∣ x ↔ (p:ℤ) ∣ x ∧ (q:ℤ) ∣ x := by
  simpa only [Nat.cast_mul,← Int.modEq_zero_iff_dvd] using
    (Int.modEq_and_modEq_iff_modEq_mul (a:=x) (b:=0) (m:=(p:ℤ)) (n:=(q:ℤ)) (by simpa using h)).symm

def nonzeroColumn (m : ℕ) (a b c : ℤ) : Mask :=
  Finset.univ.filter (fun r => ¬(m:ℤ) ∣ entries a b c r)

/-- Evaluating the actual supertotal function on integer CRT representatives. -/
def supertotal {ι : Type*} [Fintype ι] [LinearOrder ι] (p : ι → ℕ) (x : ℤ) :=
  (∑ i, total (p i) x) + ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), total (p i*p j) x

theorem supertotal_pairing {ι : Type*} [Fintype ι] [LinearOrder ι] (p : ι → ℕ) (a b c : ℤ) :
    pairing (supertotal p) a b c = (∑ i, pairing (total (p i)) a b c) +
       ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), pairing (total (p i*p j)) a b c := by
  simp only [pairing,supertotal,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem supertotal_nonneg {ι : Type*} [Fintype ι] [LinearOrder ι] (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (a b c : ℤ) : 0 ≤ pairing (supertotal p) a b c := by
  rw [supertotal_pairing]
  exact add_nonneg (Finset.sum_nonneg (fun i _ => total_nonneg (hp i) _ _ _))
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      total_nonneg (Nat.mul_pos (hp i) (hp j)) _ _ _)))

theorem supertotal_support {ι : Type*} [Fintype ι] [LinearOrder ι] (p : ι → ℕ)
    (hp : ∀ i, 1 < p i) (cop : ∀ i j, i < j → (p i).Coprime (p j)) (a b c : ℤ)
    (nonzero : ∀ r : Row, ∃ i, ¬(p i:ℤ) ∣ entries a b c r) :
    pairing (supertotal p) a b c = 0 ↔
    ∃ d : Row, ∀ i, separated d (nonzeroColumn (p i) a b c) := by
  classical
  let col := fun i => nonzeroColumn (p i) a b c
  have balance (i : ι) : (col i).card ≠ 1 := by
    let x := fun r : Row => ((entries a b c r : ℤ) : ZMod (p i))
    have hs : ∑ r, x r = 0 := by simp [Fin.sum_univ_four,x,entries]; ring
    simpa [col,nonzeroColumn,x,ZMod.intCast_zmod_eq_zero_iff_dvd] using balanced_column x hs
  have hn (i j : ι) : 1 < p i*p j := by
    have := hp i; have := hp j; nlinarith
  let single := fun i => pairing (total (p i)) a b c
  let two := fun i j => pairing (total (p i*p j)) a b c
  have eqn : pairing (supertotal p) a b c =
      (∑ i, single i) + ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), two i j := by
    exact supertotal_pairing p a b c
  rw [eqn]
  apply supertotal_zero col (by simpa [col,nonzeroColumn] using nonzero) balance single two
  · intro i; exact total_nonneg (by have := hp i; omega) _ _ _
  · intro i j _; exact total_nonneg (by have := hn i j; omega) _ _ _
  · intro i; simpa [single,col,nonzeroColumn] using total_zero_rows (hp i) a b c
  · intro i j ij
    change pairing (total (p i*p j)) a b c = 0 ↔ _
    rw [total_zero_rows (hn i j)]
    apply exists_congr
    intro r
    rw [product_dvd (cop i j ij)]
    simp [col,nonzeroColumn]


/-- In particular, the supertotal pairing vanishes on the attaching branch triples.
The first three rows have pairwise disjoint supports exactly when each column
contains at most one of these rows. No nonzero-row hypothesis is needed here. -/
theorem supertotal_disjoint {ι : Type*} [Fintype ι] [LinearOrder ι] (p : ι → ℕ)
    (hp : ∀ i, 1 < p i) (cop : ∀ i j, i < j → (p i).Coprime (p j)) (a b c : ℤ)
    (h : ∀ i, separated 3 (nonzeroColumn (p i) a b c)) :
    pairing (supertotal p) a b c = 0 := by
  classical
  have missing (i j : ι) := two_columns_miss 3 _ _ (h i) (h j)
  have single (i : ι) : pairing (total (p i)) a b c = 0 := by
    obtain ⟨r,hr,_⟩ := missing i i
    exact (total_zero_rows (hp i) a b c).2 ⟨r,by simpa [nonzeroColumn] using hr⟩
  have two (i j : ι) (ij : i < j) : pairing (total (p i*p j)) a b c = 0 := by
    obtain ⟨r,hi,hj⟩ := missing i j
    have hn : 1 < p i*p j := by have := hp i; have := hp j; nlinarith
    apply (total_zero_rows hn a b c).2
    exact ⟨r,(product_dvd (cop i j ij) _).2 ⟨by simpa [nonzeroColumn] using hi,
      by simpa [nonzeroColumn] using hj⟩⟩
  rw [supertotal_pairing]
  have row (i : ι) : (∑ j ∈ Finset.univ.filter (i < ·), pairing (total (p i*p j)) a b c) = 0 :=
    Finset.sum_eq_zero (fun j hj => two i j (Finset.mem_filter.mp hj).2)
  simp [single,row]

end Audit
