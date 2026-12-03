import WaveData
import FacetAddress

namespace Overnight.AtlasRows
open N8Audit
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
def siblingTag (k i j d : Nat) :=
  slotTag (k-1) (facetRow k i j) (OrbitHints.act OrbitHints.action (facetPerm k i j) d % 119)

def addressAt (k i j : Nat) : WaveNative.Address :=
  WaveNative.mkAddress gradeDB[k-1]! (facetRow k i j) (facetPerm k i j)

private theorem value_fact (pages : Array GradePage) (a : ByteArray) (q p d : Nat) :
    WaveNative.value a (WaveNative.mkAddress pages q p) d =
      WaveNative.tag (pages[q/400000]!) (denseRow pages[q/400000]! (q%400000))
        (a[p*119+d]!.toNat%119) := by
  change WaveNative.tag _ _ (a[119*p+d]!.toNat%119) = _
  rw [Nat.mul_comm 119 p]
  rfl

theorem value_address (k i j d : Nat) :
    WaveNative.value OrbitHints.action (addressAt k i j) d = siblingTag k i j d :=
  value_fact gradeDB[k-1]! OrbitHints.action (facetRow k i j) (facetPerm k i j) d

theorem case_of_row {k i : Nat} (d : Label) (ok : rowWave k i = true)
    (out : d ∉ cellAt k i) (hc : slotTag k i d.val ≠ 254)
    (earlier : ∀ j < k, let h := siblingTag k i j d.val
              h ≠ 254 ∧ WaveNative.threshold (deathAt k i) ≤ h) :
    (if deathAt k i = 0 then 0 < slotTag k i d.val else d ∈ extraAt k i) := by
  let w := WaveNative.threshold (deathAt k i)
  let addrs := (List.range k).map (addressAt k i)
  change (decide (deathAt k i < 128) && FacetKernel.allRows (fun e =>
    ((slotTag k i e == 254 || (if deathAt k i = 0 then decide (0 < slotTag k i e)
       else extraBitAt k i e)) || addrs.any (WaveNative.blocked OrbitHints.action w e))
       || (rowAt k i).contains e) 119) = true at ok
  have h := FacetKernel.allRows_ok ((Bool.and_eq_true _ _).mp ok).2 d.isLt
  have hmem : d.val ∉ rowAt k i := fun h => out (mem_asCell.mpr h)
  have noblock : addrs.any (WaveNative.blocked OrbitHints.action w d.val) = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨a,ha,hh⟩ := List.any_eq_true.mp hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have ej := earlier j (List.mem_range.mp hj)
    rw [WaveNative.blocked,value_address] at hh
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
    exact hh.elim ej.1 (Nat.not_lt.mpr ej.2)
  by_cases hz : deathAt k i = 0
  · simpa [hz,hc,noblock,hmem] using h
  · simpa [hz,hc,noblock,hmem,mem_extraAt] using h

theorem death_bound_of_row {k i : Nat} (h : rowWave k i = true) : deathAt k i < 128 :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

private theorem seed_check : FacetKernel.allRows (fun d => decide (0 < slotTag 0 0 d)) 119 = true := by native_decide
theorem seed_tags (d : Label) : 0 < slotTag 0 0 d.val :=
  of_decide_eq_true (FacetKernel.allRows_ok seed_check d.isLt)
end Overnight.AtlasRows
