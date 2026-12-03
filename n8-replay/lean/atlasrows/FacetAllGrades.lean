import FrontierLookup
import FacetLookupData
import OrbitHints
import FacetScanner
namespace Overnight.AtlasRows
def facetStage (k : Nat) : Bool := FacetKernel.stage OrbitHints.action (stageChunks k)
  (stageChunks (k-1)) (facetChunks k) k (counts (k-1)) (counts k)
theorem grade01 : facetStage 1 = true := by native_decide
#print axioms grade01
theorem grade02 : facetStage 2 = true := by native_decide
#print axioms grade02
theorem grade03 : facetStage 3 = true := by native_decide
#print axioms grade03
theorem grade04 : facetStage 4 = true := by native_decide
#print axioms grade04
theorem grade05 : facetStage 5 = true := by native_decide
#print axioms grade05
theorem grade06 : facetStage 6 = true := by native_decide
#print axioms grade06
theorem grade07 : facetStage 7 = true := by native_decide
#print axioms grade07
theorem grade08 : facetStage 8 = true := by native_decide
#print axioms grade08
theorem grade09 : facetStage 9 = true := by native_decide
#print axioms grade09
theorem grade10 : facetStage 10 = true := by native_decide
#print axioms grade10
theorem grade11 : facetStage 11 = true := by native_decide
#print axioms grade11
theorem grade12 : facetStage 12 = true := by native_decide
#print axioms grade12
theorem grade13 : facetStage 13 = true := by native_decide
#print axioms grade13
end Overnight.AtlasRows
