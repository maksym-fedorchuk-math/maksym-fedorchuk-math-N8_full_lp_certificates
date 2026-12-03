import DeadRawScan
import DeadBinding

namespace N8Audit.DeadArchive
open Overnight.AtlasRows DeadRawScan

theorem raw_every (f : Nat → Bool) (n : Nat) : allUp f n = every f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allUp,every,ih]

theorem every_of_forall {f : Nat → Bool} (n : Nat) (h : ∀ i<n, f i=true) : every f n=true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [every,h n (by omega)] using ih (fun i hi => h i (by omega))

theorem four_eq (a : ByteArray) (p : Nat) : getFour a p = packed a p 4 := by
  simp [getFour,getDigit,packed,Nat.add_assoc]

theorem packed_eq_digits (a : ByteArray) (f : Nat → Nat) (off b n : Nat)
    (eq : ∀ g<n, getDigit a (off+g) = f (b+g)%64) :
    packed a off n = packedFrom f b n := by
  induction n generalizing off b with
  | zero => rfl
  | succ n ih =>
    have head := eq 0 (by omega)
    have tail := ih (off+1) (b+1) (fun g hg => by simpa [Nat.add_assoc,Nat.add_comm 1 g] using eq (g+1) (by omega))
    simp only [packed,packedFrom,tail]
    exact congrArg (fun x => x+64*packedFrom f (b+1) n) (by simpa [getDigit] using head)

theorem raw_bound {l a : ByteArray} {k first count t : Nat}
    (h : rowMatches l a (rowBytes k (first+t)) (pageAt k (first+t)).deaths
      (pageAt k (first+t)).extras k (first+t) ((first+t)%400000) count t = true) :
    boundAt l a k first count t = true := by
  let i := first+t
  let j := pointer l t
  let off := (29+k)*j
  change rowMatches l a (rowBytes k i) (pageAt k i).deaths (pageAt k i).extras
    k i (i%400000) count t = true at h
  unfold boundAt
  change (if deathAt k i==0 then true else j < count && bound k i (entry a k j)) = true
  by_cases hw : deathAt k i = 0
  · simp [hw]
  · simp only [beq_iff_eq,hw,if_false,Bool.and_eq_true,decide_eq_true_eq]
    unfold rowMatches at h
    change (if deathAt k i==0 then true else _) = true at h
    simp only [beq_iff_eq,hw,if_false,Bool.and_eq_true,decide_eq_true_eq,four_eq,raw_every] at h
    refine ⟨h.1.1.1.1,?_⟩
    simp only [bound,Bool.and_eq_true,beq_iff_eq]
    refine ⟨⟨⟨h.1.1.1.2,h.1.1.2⟩,?_⟩,?_⟩
    · change (List.map Fin.val ((List.range k).map (fun g => Fin.ofNat' 119 (getDigit a (off+9+g))))) = rowAt k i
      rw [List.map_map,rowAt_eq_map]
      apply List.map_congr_left
      intro g hg
      exact beq_iff_eq.mp (every_sound h.1.2 g (List.mem_range.mp hg))
    · exact packed_eq_digits a (extraDigitAt k i) (off+9+k) 0 20
        (fun g hg => by simpa [getDigit,extraDigitAt,digit] using beq_iff_eq.mp (every_sound h.2 g hg))

theorem scan_part {lookup recs : ByteArray} {k first count start size u : Nat}
    (safe : start%400000+size ≤ 400000) (before : first≤start) (lo : start≤first+u)
    (hi : first+u<start+size)
    (ok : scan lookup recs (rowBytes k start) (pageAt k start).deaths (pageAt k start).extras
       k start (start%400000) count (start-first) size = true) :
    boundAt lookup recs k first count u = true := by
  apply raw_bound
  let t := first+u-start
  have ht : t<size := by dsimp [t]; omega
  have a : start+t=first+u := by dsimp [t]; omega
  have b : start-first+t=u := by dsimp [t]; omega
  have pg : (first+u)/400000=start/400000 := by omega
  have ofs : start%400000+t=(first+u)%400000 := by dsimp [t]; omega
  have rows : rowBytes k start = rowBytes k (first+u) := by simp [rowBytes,pg]
  have pages : pageAt k start = pageAt k (first+u) := by simp [pageAt,pg]
  unfold scan at ok
  rw [raw_every] at ok
  have v := every_sound ok t ht
  simpa only [a,b,ofs,rows,pages] using v

end N8Audit.DeadArchive
