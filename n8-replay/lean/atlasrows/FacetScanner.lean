import FacetKernel
namespace Overnight.AtlasRows.FacetKernel
def stage (a : ByteArray) (current previous charts : Array ByteArray) (k nprev n : Nat) : Bool :=
  let pm := maskArray previous (k-1) nprev
  allRows (fun i => checkRow a current charts pm k nprev i) n
end Overnight.AtlasRows.FacetKernel
