import Audit.Supertotal
import Audit.Lift

namespace Audit

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def coords (p : ι → ℕ) (x : ℤ) : ∀ i, ZMod (p i) := fun _ => x

omit [Fintype ι] [LinearOrder ι] in
private theorem coords_add (p : ι → ℕ) (a b : ℤ) :
    coords p (a+b) = coords p a + coords p b := by ext i; simp [coords]

def lifted (p : ι → ℕ) (f : Finset ι → ℚ) (x : ℤ) := f (coordSupport (coords p x))

def SetFNef (f : Finset ι → ℚ) : Prop :=
  ∀ A B C : Finset ι, A.Nonempty → B.Nonempty → C.Nonempty →
    Disjoint A B → Disjoint A C → Disjoint B C →
    0 ≤ f A+f B+f C+f (A ∪ B ∪ C)-f (A ∪ B)-f (A ∪ C)-f (B ∪ C)

omit [LinearOrder ι] in
theorem lifted_even (p : ι → ℕ) (f : Finset ι → ℚ) (a : ℤ) :
    lifted p f (-a) = lifted p f a := by
  simp [lifted,coordSupport,coords]

private theorem exchange_first (f : ℤ → ℚ) (even : ∀ t, f (-t) = f t) (a b c : ℤ) :
    pairing f (-(a+b+c)) b c = pairing f a b c := by
  unfold pairing
  rw [show -(a+b+c)+b+c = -a by ring,show -(a+b+c)+b = -(a+c) by ring,
      show -(a+b+c)+c = -(a+b) by ring]
  simp only [even]; ring

private theorem swap_first (f : ℤ → ℚ) (a b c : ℤ) : pairing f b a c = pairing f a b c := by
  unfold pairing; rw [add_comm b a]; ring

private theorem swap_ends (f : ℤ → ℚ) (a b c : ℤ) : pairing f c b a = pairing f a b c := by
  unfold pairing
  rw [show c+b+a = a+b+c by ring,add_comm c b,add_comm c a,add_comm b a]; ring

private theorem exchange_second (f : ℤ → ℚ) (even : ∀ t, f (-t) = f t) (a b c : ℤ) :
    pairing f a (-(a+b+c)) c = pairing f a b c := by
  rw [swap_first f (-(a+b+c)) a c,show a+b+c = b+a+c by ring,exchange_first f even,swap_first]

private theorem exchange_third (f : ℤ → ℚ) (even : ∀ t, f (-t) = f t) (a b c : ℤ) :
    pairing f a b (-(a+b+c)) = pairing f a b c := by
  rw [swap_ends f (-(a+b+c)) b a,show a+b+c = c+b+a by ring,exchange_first f even,swap_ends]

omit [LinearOrder ι] in
private theorem zero_vector (p : ι → ℕ) (f : Finset ι → ℚ) (hf : f ∅ = 0)
    (a b c : ℤ) (ha : ∀ i, (p i:ℤ) ∣ a) : pairing (lifted p f) a b c = 0 := by
  have h : coords p a = 0 := by
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (ha i)
  unfold pairing lifted
  simp only [coords_add,h,zero_add]
  have empty : coordSupport (0 : ∀ i, ZMod (p i)) = ∅ := by simp [coordSupport]
  rw [empty,hf]; ring

private theorem disjoint_value (p : ι → ℕ) (f : Finset ι → ℚ) (hf : SetFNef f)
    (a b c : ℤ) (ha : (coordSupport (coords p a)).Nonempty)
    (hb : (coordSupport (coords p b)).Nonempty) (hc : (coordSupport (coords p c)).Nonempty)
    (ab : Disjoint (coordSupport (coords p a)) (coordSupport (coords p b)))
    (ac : Disjoint (coordSupport (coords p a)) (coordSupport (coords p c)))
    (bc : Disjoint (coordSupport (coords p b)) (coordSupport (coords p c))) :
    0 ≤ pairing (lifted p f) a b c := by
  unfold pairing lifted
  simp only [coords_add]
  rw [disjoint_lift f _ _ _ ab ac bc]
  exact hf _ _ _ ha hb hc ab ac bc

/-- The lifted function is F-nef on the entire zero locus of the actual supertotal pairing. -/
theorem lift_on_zero (p : ι → ℕ) (hp : ∀ i, 1 < p i)
    (cop : ∀ i j, i < j → (p i).Coprime (p j))
    (f : Finset ι → ℚ) (f0 : f ∅ = 0) (hf : SetFNef f) (a b c : ℤ)
    (h : pairing (supertotal p) a b c = 0) : 0 ≤ pairing (lifted p f) a b c := by
  classical
  let u := entries a b c
  have even := lifted_even p f
  by_cases nz : ∀ r : Row, ∃ i, ¬(p i:ℤ) ∣ u r
  · obtain ⟨d,hd⟩ := (supertotal_support p hp cop a b c nz).1 h
    have member (r : Row) (i : ι) : i ∈ coordSupport (coords p (u r)) ↔ r ∈ nonzeroColumn (p i) a b c := by
      simp [coordSupport,coords,nonzeroColumn,u,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have active (r : Row) : (coordSupport (coords p (u r))).Nonempty := by
      obtain ⟨i,hi⟩ := nz r
      exact ⟨i,by simpa [coordSupport,coords,ZMod.intCast_zmod_eq_zero_iff_dvd] using hi⟩
    have dj (r s : Row) (hr : r ≠ d) (hs : s ≠ d) (ne : r ≠ s) :
        Disjoint (coordSupport (coords p (u r))) (coordSupport (coords p (u s))) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact ne (hd i r ((member r i).1 hi) s ((member s i).1 hj) hr hs)
    have good (r s t : Row) (hr : r ≠ d) (hs : s ≠ d) (ht : t ≠ d)
        (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) :=
      disjoint_value p f hf (u r) (u s) (u t) (active r) (active s) (active t)
        (dj r s hr hs rs) (dj r t hr ht rt) (dj s t hs ht st)
    fin_cases d
    · rw [← exchange_first _ even]; exact good 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [← exchange_second _ even]; exact good 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [← exchange_third _ even]; exact good 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact good 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · push_neg at nz
    obtain ⟨r,hr⟩ := nz
    apply le_of_eq
    symm
    fin_cases r
    · exact zero_vector p f f0 a b c hr
    · rw [← swap_first]; exact zero_vector p f f0 b a c hr
    · rw [← swap_ends]; exact zero_vector p f f0 c b a hr
    · rw [← exchange_first _ even]; exact zero_vector p f f0 _ b c hr

/-- Section 4.1, with an explicit uniform bound. Positive supertotal scores are
integers, so each is at least one. The theorem ranges over all CRT representatives. -/
theorem main_perturbation (p : ι → ℕ) (hp : ∀ i, 1 < p i)
    (cop : ∀ i j, i < j → (p i).Coprime (p j))
    (f : Finset ι → ℚ) (f0 : f ∅ = 0) (hf : SetFNef f) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ t ≥ C, ∀ a b c : ℤ,
      0 ≤ pairing (fun x => lifted p f x + t*(supertotal p x : ℚ)) a b c := by
  classical
  let B := ∑ S : Finset ι, |f S|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have bound (x : ℤ) : -B ≤ lifted p f x ∧ lifted p f x ≤ B := by
    apply abs_le.mp
    exact Finset.single_le_sum (s:=Finset.univ) (fun S _ => abs_nonneg (f S))
      (Finset.mem_univ (coordSupport (coords p x)))
  refine ⟨7*B, by linarith, ?_⟩
  intro t ht a b c
  rw [pairing_linear]
  have castPair : pairing (fun x => (supertotal p x : ℚ)) a b c =
      ((pairing (supertotal p) a b c : ℤ) : ℚ) := by simp [pairing]
  rw [castPair]
  have n := supertotal_nonneg p (fun i => Nat.zero_lt_of_lt (hp i)) a b c
  rcases n.eq_or_lt with h|h
  · rw [← h]; simpa using lift_on_zero p hp cop f f0 hf a b c h.symm
  · have one : (1:ℤ) ≤ pairing (supertotal p) a b c := by omega
    have oneQ : (1:ℚ) ≤ ((pairing (supertotal p) a b c : ℤ) : ℚ) := by exact_mod_cast one
    have gain := mul_le_mul_of_nonneg_left oneQ (by linarith : 0 ≤ t)
    have lo : -(7*B) ≤ pairing (lifted p f) a b c := by
      unfold pairing
      linarith [(bound a).1,(bound b).1,(bound c).1,(bound (a+b+c)).1,
        (bound (a+b)).2,(bound (a+c)).2,(bound (b+c)).2]
    linarith

end Audit
