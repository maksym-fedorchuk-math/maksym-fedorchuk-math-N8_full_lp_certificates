import DeadRecordScan
import DeadSemantics

namespace N8Audit.DeadArchive
open DeadRawScan DeadRecordScan

theorem record_pack (a : ByteArray) (off n : Nat) : pack a off n = packed a off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp only [pack,packed,ih,getDigit]

theorem checkRecord_eq (a s : ByteArray) (k num i : Nat) :
    checkRecord a s k num i = good s (entry a k i) num := by
  have four (p : Nat) : getFour a p = packed a p 4 := by simp [getFour,getDigit,packed,Nat.add_assoc]
  simp only [checkRecord,good,entry,neg,pos,record_pack,four,getDigit]

theorem checkChunk_eq (a s : ByteArray) (k num size : Nat) :
    checkChunk a s k num size = allGood a s k num size := by
  unfold checkChunk allGood
  congr 1
  induction size with
  | zero => rfl
  | succ n ih => simp only [allUp,every,checkRecord_eq,ih]

end N8Audit.DeadArchive
