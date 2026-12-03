import FacetAddress
namespace Overnight.AtlasRows
private def firstRow (chart : ByteArray) :=
  FacetKernel.checkLocal OrbitHints.action N8Audit.FrontierChunk002.bytes chart
    (FacetKernel.maskArray (stageChunks 2) 2 14) 3 14 0
private def original := Facets002.bytes

/-- The first size-three chart transports [57,60] to [56,57] using marking
permutation 144 (partition IDs are zero based). The next three variants
introduce a wrong in-range parent row, an identity map or a bad index. -/
theorem chart_negative_controls :
    firstRow original = true ∧
    firstRow (original.set! 0 33) = false ∧
    firstRow (((original.set! 4 32).set! 5 32).set! 6 32) = false ∧
    firstRow (original.set! 3 95) = false := by native_decide
#print axioms chart_negative_controls
end Overnight.AtlasRows
