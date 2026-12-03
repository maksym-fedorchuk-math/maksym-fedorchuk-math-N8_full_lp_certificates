import PositiveSemantics
import PositiveChecked
namespace Overnight.PositiveSlots
open Overnight.AtlasRows N8Audit

/-- The literal sparse certificates attribute every positive slot to a true
published child of its exact grade, or to one of the 3,929 critical witnesses. -/
theorem positive_sound (k i : Nat) (hi : i < counts k) (d : Label)
    (pos : 0 < slotTag k i d.val) :
    slotPerm k i d.val < 40320 ∧
      (if slotTag k i d.val = 254 then
        slotChild k i d.val < criticalTable.size ∧
          Hits (slotPerm k i d.val) (sourceCritical (slotChild k i d.val)) (insert d (cellAt k i))
       else slotChild k i d.val < counts (k+1) ∧
          slotTag k i d.val = (if deathAt (k+1) (slotChild k i d.val) = 0 then 255
                                else deathAt (k+1) (slotChild k i d.val)) ∧
          Hits (slotPerm k i d.val) (cellAt (k+1) (slotChild k i d.val)) (insert d (cellAt k i))) :=
  positive_sound_of_check positive_tables_pass k i hi d pos
#print axioms positive_sound
end Overnight.PositiveSlots
