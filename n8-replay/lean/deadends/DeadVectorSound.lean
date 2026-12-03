import DeadVectorScan
import DeadSemantics

namespace N8Audit.DeadArchive
open DeadRawScan DeadVectorScan
open scoped BigOperators

def pairRows : Array (List PairAtMark) := .ofFn (fun d : Label =>
  (List.finRange 21).filter (fun p => hits d.val 7 p.val))

theorem rowPairs_ok : ∀ d : Label,
    pairRows[d.val]!.Nodup ∧ pairRows[d.val]!.toFinset=fastPairs d := by native_decide

theorem list_score (v : Array ℤ) (l : List PairAtMark) (hn : l.Nodup) :
    sparseScore v l = ∑ p ∈ l.toFinset, v[p.val]! := by
  induction l with
  | nil => simp [sparseScore]
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    have outside : x ∉ xs.toFinset := fun h => hn'.1 (List.mem_toFinset.mp h)
    simp only [sparseScore,List.foldr_cons,List.toFinset_cons,Finset.sum_insert outside]
    exact congrArg (fun q : ℤ => v[x.val]!+q) (ih hn'.2)

theorem score_from_pairs (v : Array ℤ) (d : Label) :
    sparseScore v pairRows[d.val]! = fastScore v d := by
  have q := list_score v _ (rowPairs_ok d).1
  simpa only [(rowPairs_ok d).2,fastScore] using q

def fastVectorOK (z s : ByteArray) (i : Nat) : Bool :=
  vectorSigns pairRows (Array.ofFn (fromLastPair (coeff z i))) (neg s i) (pos s i)

theorem fast_vector_sound {z s : ByteArray} {i : Nat} (h : fastVectorOK z s i=true) :
    vectorOK z s i=true := by
  apply decide_eq_true
  intro d
  unfold fastVectorOK vectorSigns at h
  have allEq (f : Nat → Bool) (n : Nat) : allUp f n = every f n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [allUp,every,ih]
  rw [allEq] at h
  have v := every_sound h d.val d.isLt
  simpa only [score_from_pairs,Bool.and_eq_true,beq_iff_eq] using v

theorem vectors_sound (z s : ByteArray) (n : Nat) (h : every (fastVectorOK z s) n = true) :
    every (vectorOK z s) n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have one := every_sound h n (by omega)
    have rest : every (fastVectorOK z s) n=true := by simpa [every,one] using h
    simp only [every,fast_vector_sound one,if_true,ih rest]

end N8Audit.DeadArchive
