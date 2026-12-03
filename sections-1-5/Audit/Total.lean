import Audit.Cyclic

namespace Audit

/-- The harmless k=0 term is zero. -/
def total (m : ℕ) (x : ℤ) : ℤ :=
  ∑ k ∈ Finset.range m, standard m (k*x)

theorem total_pairing (m : ℕ) (a b c : ℤ) :
    pairing (total m) a b c =
    ∑ k ∈ Finset.range m, pairing (standard m) (k*a) (k*b) (k*c) := by
  simp only [pairing,total,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]

private theorem negResidue {m : ℤ} (hm : 0 < m) (x : ℤ) (h : x%m ≠ 0) :
    (-x)%m = m-x%m := by
  rw [Int.neg_emod_eq_sub_emod, ← Int.sub_emod_emod]
  exact Int.emod_eq_of_lt (by have := Int.emod_lt_of_pos x hm; omega)
    (by have := Int.emod_nonneg x (by omega : m ≠ 0); omega)

theorem standard_residues {m : ℤ} (hm : 0 < m) (x : ℤ) :
    standard m x = (x%m)*((m-x)%m) := by
  unfold standard quad
  by_cases h : x%m = 0
  · simp [h]
  · rw [← Int.neg_emod_eq_sub_emod,negResidue hm x h]

theorem standard_even {m : ℤ} (hm : 0 < m) (x : ℤ) :
    standard m (-x) = standard m x := by
  unfold standard quad
  by_cases h : x%m = 0
  · have hn := Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero h))
    simp [h,hn]
  · rw [negResidue hm x h]; ring

private theorem positiveWindow {m : ℤ} (hm : 0 < m) (a b c : ℤ)
    (ha : 0 < a%m) (hb : 0 < b%m) (hc : 0 < c%m)
    (hs : m < a%m+b%m+c%m ∧ a%m+b%m+c%m < 2*m) :
    0 < pairing (standard m) a b c := by
  let d := 2*m-(a%m+b%m+c%m)
  have hd : 0 < d ∧ d < m := by dsimp [d]; omega
  have sum : a%m+b%m+c%m+d = 2*m := by dsimp [d]; ring
  have dvd : m ∣ a%m+b%m+c%m+d := ⟨2,by rw [sum]; ring⟩
  have lt (x : ℤ) := Int.emod_lt_of_pos x hm
  rw [← standard_reduce m,standard_formula hm ⟨ha.le,lt a⟩ ⟨hb.le,lt b⟩
    ⟨hc.le,lt c⟩ ⟨hd.1.le,hd.2⟩ dvd,if_neg (by omega)]
  apply mul_pos (by omega)
  unfold distance
  have := lt a; have := lt b; have := lt c; omega

private def res (m : ℕ) (k : ℕ) (x : ℤ) := ((k:ℤ)*x) % (m:ℤ)
private def weight (m k : ℕ) (a b c : ℤ) := res m k a + res m k b + res m k c

/-- Crossing a modulus in one coordinate incurs a loss of exactly m. -/
private theorem step {m : ℕ} (hm : 0 < m) (k : ℕ) (x : ℤ) :
    res m (k+1) x = res m k x + x%m ∨
    res m (k+1) x = res m k x + x%m - m := by
  have hp : 0 < (m:ℤ) := by exact_mod_cast hm
  have hs : res m (k+1) x = (res m k x + x%m)%m := by
    simp [res,add_mul,Int.add_emod]
  have lo := Int.emod_nonneg ((k:ℤ)*x) hp.ne'
  have hi := Int.emod_lt_of_pos ((k:ℤ)*x) hp
  have xl := Int.emod_nonneg x hp.ne'
  have xh := Int.emod_lt_of_pos x hp
  rw [hs]; unfold res
  by_cases h : ((k:ℤ)*x)%m + x%m < m
  · left; exact Int.emod_eq_of_lt (by omega) h
  · right
    rw [← Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem smallWitness {m : ℕ} (hm : 1 < m) (a b c : ℤ)
    (ha : 0 < a%m) (hb : 0 < b%m) (hc : 0 < c%m)
    (hs : a%m+b%m+c%m < m) :
    ∃ k < m, 0 < pairing (standard m) (k*a) (k*b) (k*c) := by
  classical
  have hp : 0 < (m:ℤ) := by omega
  have last (x : ℤ) (hx : 0 < x%m) : res m (m-1) x = m-x%m := by
    unfold res
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    simp only [Nat.cast_one,sub_mul,one_mul]
    rw [show (m:ℤ)*x-x = -x+x*m by ring,Int.add_mul_emod_self_right,negResidue hp _ (by omega)]
  have endHigh : (m:ℤ) < weight m (m-1) a b c := by
    unfold weight; rw [last _ ha,last _ hb,last _ hc]; omega
  let P := fun k => (m:ℤ) < weight m k a b c
  have ex : ∃ k, P k := ⟨m-1,endHigh⟩
  let t := Nat.find ex
  have high : (m:ℤ) < weight m t a b c := Nat.find_spec ex
  have tle : t ≤ m-1 := Nat.find_min' ex endHigh
  obtain ⟨k,hk⟩ : ∃ k, t = k+1 := by
    have nz : t ≠ 0 := by
      intro h; simp [h, weight,res] at high; omega
    exact ⟨t-1,by omega⟩
  have prev : weight m k a b c ≤ m := by
    have hh : k < Nat.find ex := by change k < t; omega
    exact le_of_not_gt (Nat.find_min ex hh)
  have rk (x : ℤ) : 0 ≤ res m k x := Int.emod_nonneg _ hp.ne'
  have flags := And.intro (step (by omega : 0 < m) k a)
    (And.intro (step (by omega : 0 < m) k b) (step (by omega : 0 < m) k c))
  rw [hk] at high
  unfold weight at prev high
  have aa := rk a; have bb := rk b; have cc := rk c
  have pa : 0 < res m (k+1) a := by omega
  have pb : 0 < res m (k+1) b := by omega
  have pc : 0 < res m (k+1) c := by omega
  have top : res m (k+1) a + res m (k+1) b + res m (k+1) c < 2*m := by omega
  exact ⟨k+1, by omega, positiveWindow hp _ _ _ pa pb pc ⟨high,top⟩⟩

private theorem witness {m : ℕ} (hm : 1 < m) (a b c : ℤ)
    (ha : a%m ≠ 0) (hb : b%m ≠ 0) (hc : c%m ≠ 0) (hd : (a+b+c)%m ≠ 0) :
    ∃ k < m, 0 < pairing (standard m) (k*a) (k*b) (k*c) := by
  have hp : 0 < (m:ℤ) := by omega
  have posR (x : ℤ) (h : x%m ≠ 0) : 0 < x%m := by have := Int.emod_nonneg x hp.ne'; omega
  have ap := posR a ha; have bp := posR b hb; have cp := posR c hc
  have notMult (k : ℤ) : a%m+b%m+c%m ≠ k*m := by
    intro h
    apply hd
    calc
      _ = (a%m+b%m+c%m)%m := by simp [Int.add_emod]
      _ = 0 := by rw [h]; simp
  have nm := notMult 1; have n2 := notMult 2
  by_cases h : a%m+b%m+c%m < m
  · exact smallWitness hm a b c ap bp cp h
  by_cases h2 : a%m+b%m+c%m < 2*m
  · refine ⟨1,hm,?_⟩
    simpa using positiveWindow hp a b c ap bp cp ⟨by omega,h2⟩
  have na := negResidue hp a ha; have nb := negResidue hp b hb; have nc := negResidue hp c hc
  have al := Int.emod_lt_of_pos a hp; have bl := Int.emod_lt_of_pos b hp; have cl := Int.emod_lt_of_pos c hp
  obtain ⟨k,hk,hp'⟩ := smallWitness hm (-a) (-b) (-c) (by omega) (by omega) (by omega) (by omega)
  refine ⟨k,hk,?_⟩
  simpa only [pairing,mul_neg,← neg_add,standard_even hp] using hp'

theorem total_nonneg {m : ℕ} (hm : 0 < m) (a b c : ℤ) : 0 ≤ pairing (total m) a b c := by
  rw [total_pairing]
  exact Finset.sum_nonneg (fun k _ => standard_nonneg (by exact_mod_cast hm) _ _ _)

theorem total_positive {m : ℕ} (hm : 1 < m) (a b c : ℤ)
    (ha : a%m ≠ 0) (hb : b%m ≠ 0) (hc : c%m ≠ 0) (hd : (a+b+c)%m ≠ 0) :
    0 < pairing (total m) a b c := by
  obtain ⟨k,hk,H⟩ := witness hm a b c ha hb hc hd
  rw [total_pairing]
  exact lt_of_lt_of_le H (Finset.single_le_sum (s := Finset.range m)
    (fun j _ => standard_nonneg (by omega : 0 < (m:ℤ)) ((j:ℤ)*a) (j*b) (j*c))
    (Finset.mem_range.mpr hk))

end Audit
