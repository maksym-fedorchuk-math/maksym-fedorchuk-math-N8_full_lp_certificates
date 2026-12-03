import WaveLevels
import WaveChecks
import Mathlib.Tactic.IntervalCases
namespace Overnight.AtlasRows
open N8Audit
theorem valid_row {k i : Nat} (hk : 1 ≤ k) (hK : k ≤ 12) (hi : i < counts k) :
    rowWave k i = true := by
  apply stageWave_at _ hi
  interval_cases k
  · exact wave_level_1
  · exact wave_level_2
  · exact wave_level_3
  · exact wave_level_4
  · exact wave_level_5
  · exact wave_level_6
  · exact wave_level_7
  · exact wave_level_8
  · exact wave_level_9
  · exact wave_level_10
  · exact wave_level_11
  · exact wave_level_12

theorem death_bound {k i : Nat} (hk : 1 ≤ k) (hK : k ≤ 12) (hi : i < counts k) :
    deathAt k i < 128 := death_bound_of_row (valid_row hk hK hi)

theorem wave_case {k i : Nat} (hk : 1 ≤ k) (hK : k ≤ 12) (hi : i < counts k)
    (d : Label) (out : d ∉ cellAt k i) (hc : slotTag k i d.val ≠ 254)
    (earlier : ∀ j < k, let h := siblingTag k i j d.val
      h ≠ 254 ∧ WaveNative.threshold (deathAt k i) ≤ h) :
    (if deathAt k i = 0 then 0 < slotTag k i d.val else d ∈ extraAt k i) :=
  case_of_row d (valid_row hk hK hi) out hc earlier

#print axioms wave_case
#print axioms death_bound
#print axioms seed_tags
end Overnight.AtlasRows
