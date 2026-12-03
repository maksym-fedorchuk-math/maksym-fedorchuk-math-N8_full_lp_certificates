import JobEvidence
import FacetBinding
import PositiveSlots
import DeadAtlasRows

/-! The original deadend masks, signed critical witnesses, positive pointers, all
deletion charts, and endpoint checks have already been discharged here. -/
namespace Overnight.AtlasRows
open N8Audit Overnight.N8Geometry Overnight.PositiveSlots

def allWaveRows : Bool :=
  (List.range 12).all (fun j => stageWave (j+1) 0 (counts (j+1)))

theorem recorded_of_waves
    (waves : ∀ {k i : Nat}, 1≤k → k≤12 → i<counts k → rowWave k i = true) :
    Binding.Evidence slotChild slotPerm :=
  evidence_of_checks positive_tables_pass facet_row_OK waves separatorAt

/-- The entire rational quotient theorem follows from one fixed computable boolean
over the literal wave tables and marking permutations. -/
theorem quotient_of_wave_check (all : allWaveRows=true)
    (D : rationalPicardPresentation) (fnef : ∀ j, 0≤evalF D j) :
    ∃ b : Label → ℚ, (∀ i, 0≤b i) ∧ D=boundaryClass b := by
  refine Binding.strong_F (recorded_of_waves ?_) D fnef
  intro k i hk hK hi
  cases k with
  | zero => omega
  | succ k =>
    exact stageWave_at (List.all_eq_true.mp all k (List.mem_range.mpr (by omega))) hi

#print axioms recorded_of_waves
#print axioms quotient_of_wave_check
end Overnight.AtlasRows
