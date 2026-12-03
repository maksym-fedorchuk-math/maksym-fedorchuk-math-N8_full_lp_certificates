import PositiveFastSound

namespace Overnight.PositiveSlots
open Overnight.AtlasRows N8Audit

theorem checked_at {k i : Nat} (hi : i < counts k) (allok : allValid = true) :
    checkRow k i (i%block k) (page k (i/block k)) = true := by
  have hk : k<13 := by
    by_contra! hn
    have hz : counts k = 0 := by unfold counts; split <;> omega
    omega
  have width : 0 < block k := by unfold block; split <;> decide
  have pass := List.all_eq_true.mp allok k (List.mem_range.mpr hk)
  have hz : i/block k < numBlocks k := by
    unfold numBlocks
    have hb : i ≤ counts k-1 := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hb)
  have test := List.all_eq_true.mp pass (i/block k) (List.mem_range.mpr hz)
  rw [fastSpan_eq] at test
  have divide : i/block k * block k + i%block k = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i (block k)
  have remSmall : i%block k < spanLength k (i/block k) := by
    have := Nat.mod_lt i width
    unfold spanLength
    omega
  simpa only [divide] using checkSpan_at test remSmall

theorem positive_sound_of_check (allok : allValid = true) (k i : Nat) (hi : i < counts k) (d : Label)
    (pos : 0 < slotTag k i d.val) :
    slotPerm k i d.val < 40320 ∧
      (if slotTag k i d.val = 254 then
        slotChild k i d.val < criticalTable.size ∧
          Hits (slotPerm k i d.val) (sourceCritical (slotChild k i d.val)) (insert d (cellAt k i))
       else slotChild k i d.val < counts (k+1) ∧
          slotTag k i d.val = (if deathAt (k+1) (slotChild k i d.val) = 0 then 255
                                else deathAt (k+1) (slotChild k i d.val)) ∧
          Hits (slotPerm k i d.val) (cellAt (k+1) (slotChild k i d.val)) (insert d (cellAt k i))) := by
  have h := checkRow_at (checked_at hi allok) d pos
  have hreal := verifyEntry_sound h
  by_cases tag : slotTag k i d.val = 254
  · simpa only [tag,if_true,slotPerm,slotChild,globalEntry,packedSlot] using hreal
  · simpa only [tag,if_false,beq_iff_eq,slotPerm,slotChild,globalEntry,packedSlot] using hreal

end Overnight.PositiveSlots
