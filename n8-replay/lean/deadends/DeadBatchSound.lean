import DeadVectorBatch
import DeadVectorSound
import DeadRecordSound
namespace N8Audit.DeadArchive
open DeadVectorBatch DeadRawScan DeadRecordScan
open scoped BigOperators

theorem finRange_sum (f : Fin 20 → ℤ) :
    ((List.finRange 20).map f).sum = ∑ j : Fin 20, f j := by
  have aux (l : List (Fin 20)) (hn : l.Nodup) : (l.map f).sum = ∑j∈l.toFinset,f j := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have h := List.nodup_cons.mp hn
      simp only [List.map_cons,List.sum_cons,List.toFinset_cons,
        Finset.sum_insert (show x∉xs.toFinset from fun hx => h.1 (List.mem_toFinset.mp hx)),ih h.2]
  simpa only [show (List.finRange 20).toFinset=Finset.univ by decide] using
    aux (List.finRange 20) (by decide)

theorem readZ_eq (a : ByteArray) (i : Nat) (j : Fin 20) :
    readZ a i j = coeff a i j := by simp [readZ,coeff,getDigit,packed]

theorem lastWeight_eq (a : ByteArray) (i : Nat) : lastWeight a i=fromLastPair (coeff a i) := by
  funext p
  refine Fin.lastCases ?_ (fun j => ?_) p
  · rw [fromLastPair,Fin.lastCases_last]
    simp only [lastWeight,Fin.val_last,lt_irrefl,dif_neg,finRange_sum]
    simp [readZ_eq]
  · simp [lastWeight,fromLastPair,readZ_eq,j.isLt]

theorem batch_sound (a s : ByteArray) (n : Nat) (h : batch a s pairRows n = true) :
    every (vectorOK a s) n = true := by
  apply vectors_sound
  have eq (i : Nat) : vector a s pairRows i = fastVectorOK a s i := by
    simp only [vector,fastVectorOK,lastWeight_eq,neg,pos,record_pack]
  unfold batch at h
  have ar (f : Nat → Bool) (q : Nat) : allUp f q = every f q := by
    induction q with
    | zero => rfl
    | succ q ih => simp only [allUp,every,ih]
  simpa only [ar,show vector a s pairRows=fastVectorOK a s by funext i; exact eq i] using h
end N8Audit.DeadArchive
