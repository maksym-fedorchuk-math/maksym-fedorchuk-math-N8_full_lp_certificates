import Audit.GKM
import Audit.GraphTails
import Audit.Partitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-! Type-checked gluing of the tail graph construction, strict-partition
induction and the genus bound. TailGeometry consists of geometric inputs;
TailFormula records the cyclic coefficient and graph interpretation of a
single symmetric divisor's attaching pullbacks. -/
namespace Audit.TailCorollaries
open Bridge GKM GraphTails Ascent Partitions

def bag {I : Type} [Fintype I] (v : I → ℕ) : Multiset ℕ :=
  ∑ i, ({v i} : Multiset ℕ)

theorem bag_option {I : Type} [Fintype I] (a : ℕ) (v : I → ℕ) :
    bag (Option.elim' a v) = a ::ₘ bag v := by
  simp [bag,Fintype.sum_option]

theorem bag_get (l : List ℕ) : bag l.get = (l : Multiset ℕ) := by
  induction l with
  | nil => simp [bag]
  | cons x l ih =>
    change (∑ i : Fin (l.length+1), ({(x::l).get i} : Multiset ℕ)) = _
    rw [Fin.sum_univ_succ]
    change {x} + bag l.get = _
    rw [ih]
    simp

theorem exists_indexed (t : Multiset ℕ) :
    ∃ v : Fin t.card → ℕ, bag v = t := by
  induction t using Quotient.inductionOn with
  | _ l => exact ⟨l.get,bag_get l⟩

theorem mem_bag {I : Type} [Fintype I] (v : I → ℕ) (i : I) : v i ∈ bag v := by
  classical
  unfold bag
  apply (Finset.mem_sum (f := fun j => ({v j} : Multiset ℕ)) Finset.univ (v i)).2
  exact ⟨i,Finset.mem_univ _,by simp⟩

/-- The attaching pullback of a symmetric divisor only depends on the positive
integer partition. The geometric criterion for nefness only asks about stable
sources, and the three-marked source is a point. -/
structure TailGeometry (g : Geometry) where
  effective : {n : ℕ} → g.Div n → Prop
  attach {n : ℕ} (D : g.Div n) (s : Multiset ℕ) : g.Div s.card
  three (D : g.Div 3) : effective D
  pull_fnef {n : ℕ} (D : g.Div n) (sy : g.Symmetric D) (fn : g.FNef D)
    (s : Multiset ℕ) (positive : ∀ x ∈ s, 0 < x) (total : s.sum = n)
    (stable : 4 ≤ s.card) : g.FNef (attach D s)
  stratal_nef {n : ℕ} (D : g.Div n) (hn : 4 ≤ n) (sy : g.Symmetric D)
    (tails : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → s.sum = n → 3 ≤ s.card →
      effective (attach D s)) : g.Nef D

/-- The coefficient function is normalized, even and group F-nef. Its
value on either side of an attaching partition depends on the sum of the
masses on that side. Effective boundary representatives in the rational
Keel presentation are equivalently the displayed graph certificates. -/
structure TailFormula {g : Geometry} (h : TailGeometry g) {n : ℕ} (D : g.Div n) where
  f : ZMod n → ℚ
  zero : f 0 = 0
  even : ∀ x, f (-x) = f x
  fnef : GroupFNef f
  graph {I : Type} [Fintype I] [DecidableEq I] (v : I → ℕ)
    (pos : ∀ i, 0 < v i) (total : (bag v).sum = n) (stable : 3 ≤ (bag v).card) :
    h.effective (h.attach D (bag v)) ↔
    ∃ w, certifies f (fun i => (v i : ZMod n)) w

def strongAt {g : Geometry} (h : TailGeometry g) (m : ℕ) :=
  ∀ D : g.Div m, g.FNef D → h.effective D

private theorem point_case {g : Geometry} (h : TailGeometry g) {n : ℕ} (D : g.Div n)
    (s : Multiset ℕ) (hs : s.card = 3) : h.effective (h.attach D s) := by
  have point (m : ℕ) (hm : m = 3) (X : g.Div m) : h.effective X := by
    subst m
    exact h.three X
  exact point _ hs _

/-- Lemma 5.3 for attaching divisors, given their explicit coefficient
interpretation. The two graphs have genuinely different finite vertex sets. -/
theorem tail_ascent {g : Geometry} (h : TailGeometry g) {n : ℕ} (D : g.Div n)
    (F : TailFormula h D) (a : ℕ) (t : Multiset ℕ) (ha : 0 < a)
    (pos : ∀ x ∈ t, 0 < x) (total : a+(a+t.sum) = n) (stable : 3 ≤ t.card+1)
    (eff : h.effective (h.attach D ((a+a) ::ₘ t))) :
    h.effective (h.attach D (a ::ₘ a ::ₘ t)) := by
  obtain ⟨v,hv⟩ := exists_indexed t
  have hp : ∀ i, 0 < v i := fun i => pos _ (hv ▸ mem_bag v i)
  let u := Option.elim' (a+a) v
  let z := Option.elim' a (Option.elim' a v)
  have bu : bag u = (a+a) ::ₘ t := by simp [u,bag_option,hv]
  have bz : bag z = a ::ₘ a ::ₘ t := by simp [z,bag_option,hv]
  have pu : ∀ i, 0 < u i := by rintro (x|x) <;> simp [u,ha,hp]
  have pz : ∀ i, 0 < z i := by rintro (_|(_|x)) <;> simp [z,ha,hp]
  have hu := F.graph u pu (by simpa [bu,add_assoc] using total) (by simpa [bu] using stable)
  have hz := F.graph z pz (by simpa [bz,add_assoc] using total) (by simp [bz]; omega)
  rw [←bz]
  apply hz.2
  have eu := hu.1 (bu.symm ▸ eff)
  let A : ZMod n := a
  let V := fun i => (v i : ZMod n)
  have idu : (fun i => (u i : ZMod n)) = Option.elim' (A+A) V := by
    funext i
    cases i <;> simp [u,A,V]
  have idz : (fun i => (z i : ZMod n)) = Option.elim' A (Option.elim' A V) := by
    funext i
    rcases i with _|(_|x) <;> rfl
  rw [idu] at eu
  rw [idz]
  exact ascent F.even F.fnef V A eu

/-- Proposition 5.1 for positive, fixed-total partitions in the stable range. -/
theorem strict_attaching_tails {g : Geometry} (h : TailGeometry g) {n : ℕ} (D : g.Div n)
    (F : TailFormula h D) :
    (∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → s.sum = n →
      3 ≤ s.card → h.effective (h.attach D s)) ↔
    (∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → s.sum = n → s.Nodup →
      3 ≤ s.card → h.effective (h.attach D s)) := by
  apply strict_reduction n (fun s => 3 ≤ s.card → h.effective (h.attach D s))
  intro a t ha ht total prev stable
  by_cases tiny : (a ::ₘ a ::ₘ t).card = 3
  · exact point_case h D _ tiny
  · have old : 3 ≤ t.card + 1 := by simp at tiny stable; omega
    exact tail_ascent h D F a t ha ht total old (prev (by simpa using old))

/-- Theorem 1.4 and Corollary 5.2 at any cutoff k, with the bound in the
integer-division form used in the manuscript. -/
theorem strong_to_symmetric {g : Geometry} (h : TailGeometry g)
    (formula : ∀ {n} (D : g.Div n), 4 ≤ n → g.Symmetric D → g.FNef D → Nonempty (TailFormula h D))
    (k : ℕ) (small : ∀ m, 4 ≤ m → m ≤ k → strongAt h m)
    (n : ℕ) (hn : 4 ≤ n) (bound : n ≤ (k+1)*(k+2)/2-1) : symmetricAt g n := by
  intro D sy fn
  obtain ⟨F⟩ := formula D hn sy fn
  apply h.stratal_nef D hn sy
  apply (strict_attaching_tails h D F).2
  intro s pos total strict stable
  by_cases point : s.card = 3
  · exact point_case h D s point
  · have four : 4 ≤ s.card := by omega
    have hcut := strict_card_cutoff s k strict pos (by rw [total]; omega)
    exact small _ four hcut _ (h.pull_fnef D sy fn s pos total four)

/-- The positive-partition case of Corollary 5.2 at k=8. Smaller stable
sources are handled by the Strong F-conjecture, other tails by graph ascent. -/
theorem symmetric_through_44 {g : Geometry} (h : TailGeometry g)
    (formula : ∀ {n} (D : g.Div n), 4 ≤ n → g.Symmetric D → g.FNef D → Nonempty (TailFormula h D))
    (smaller : ∀ m, 4 ≤ m → m ≤ 7 → strongAt h m) (eight : strongAt h 8) :
    ∀ n, 4 ≤ n → n ≤ 44 → symmetricAt g n := by
  intro n hn h44 D sy fn
  obtain ⟨F⟩ := formula D hn sy fn
  apply h.stratal_nef D hn sy
  intro s pos total stable
  let E := fun r : Multiset ℕ => r.sum = n → 3 ≤ r.card → h.effective (h.attach D r)
  apply through_44 E _ _ s pos (total ▸ h44) total stable
  · intro r pr _ card eqn hr
    by_cases three : r.card = 3
    · exact point_case h D r three
    · have big : 4 ≤ r.card := by omega
      have low : strongAt h r.card := by
        rcases eq_or_lt_of_le card with eq|lt
        · exact eq ▸ eight
        · exact smaller _ big (by omega)
      exact low _ (h.pull_fnef _ sy fn r pr eqn big)
  · intro a t ha ht prev eqn hr
    by_cases tiny : (a ::ₘ a ::ₘ t).card = 3
    · exact point_case h D _ tiny
    · simp only [Multiset.sum_cons] at eqn
      have p : 3 ≤ t.card+1 := by simp at tiny hr; omega
      exact tail_ascent h D F a t ha ht eqn p
        (prev (by simpa [add_assoc] using eqn) (by simpa using p))

/-- Corollary 1.5. The genus-zero conclusion is independent of characteristic.
The positive-genus conclusion requires characteristic different from two. -/
theorem corollary_1_5 {g : Geometry} (h : TailGeometry g)
    (formula : ∀ {n} (D : g.Div n), 4 ≤ n → g.Symmetric D → g.FNef D → Nonempty (TailFormula h D))
    (smaller : ∀ m, 4 ≤ m → m ≤ 7 → strongAt h m) (eight : strongAt h 8)
    {p : ℕ} (fam : GKM.Families g p) (G : GKM.BridgeInputs fam) :
    (∀ n, 4 ≤ n → n ≤ 44 → symmetricAt g n) ∧
    (p ≠ 2 → ∀ gen, 2 ≤ gen → gen ≤ 44 → GKM.positiveAt fam gen 0) := by
  have z := symmetric_through_44 h formula smaller eight
  exact ⟨z,fun char => GKM.unpointed_through_44 fam G char z⟩

#print axioms corollary_1_5
end Audit.TailCorollaries
