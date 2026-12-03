import PositiveSlotCore
namespace Overnight.PositiveSlots

/-- At the empty parent and added partition 0, the saved one-element child is
row 2 and requires a nonidentity marking permutation. An identity transporter,
a fabricated death grade and an out-of-range critical index are each rejected. -/
theorem seed_mutations :
    verifyEntry (sourceMask 0 0) 0 0 255 2 11824 0 = true ∧
    verifyEntry (sourceMask 0 0) 0 0 255 2 0 0 = false ∧
    verifyEntry (sourceMask 0 0) 0 0 1 2 11824 0 = false ∧
    verifyEntry (sourceMask 0 0) 0 0 254 3929 11824 0 = false := by native_decide
#print axioms seed_mutations
end Overnight.PositiveSlots
