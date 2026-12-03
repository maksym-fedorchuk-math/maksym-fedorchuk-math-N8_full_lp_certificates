import SlotRuntime
import PositiveLookupData
import PositiveSlotCore
import SlotGrades
namespace Overnight.PositiveSlots
open Overnight.AtlasRows N8Audit SlotBits

def view (k : Nat) : Fast.View :=
  ⟨stageChunks k,stageChunks (k+1),gradeDB,critArray,OrbitHints.action,counts (k+1)⟩

def numBlocks (k : Nat) := (counts k-1)/block k+1
def page (k q : Nat) := (bySize k)[q]!
def spanLength (k q : Nat) := min (counts k - q*block k) (block k)
def stageValid (k : Nat) : Bool :=
  let v := view k
  (List.range (numBlocks k)).all fun q =>
    Fast.span v k (q*block k) (page k q) (spanLength k q)
def allValid : Bool := (List.range 13).all stageValid
def globalEntry (k i d : Nat) :=
  recordAt (page k (i/block k))
    (beginAt (page k (i/block k)) (i%block k)+(slotLabels k i).idxOf d)
def slotChild (k i d : Nat) := globalEntry k i d / 40320
def slotPerm (k i d : Nat) := globalEntry k i d % 40320
end Overnight.PositiveSlots
