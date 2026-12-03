import FrontierLookup
import FacetLookupData
import WaveNative
import SlotGrades
import OrbitHints
namespace Overnight.AtlasRows
def stageWave (k start n : Nat) :=
  WaveNative.segment OrbitHints.action gradeDB[k-1]! gradeDB[k]!
    (stageChunks k) (facetChunks k) k start n
def rowWave (k i : Nat) :=
  WaveNative.one OrbitHints.action gradeDB[k-1]! gradeDB[k]!
    (stageChunks k) (facetChunks k) k i
theorem stageWave_at {k n : Nat} (h : stageWave k 0 n = true) {i : Nat} (hi : i<n) :
    rowWave k i = true := by
  simpa [rowWave] using FacetKernel.allRows_ok h hi
end Overnight.AtlasRows
