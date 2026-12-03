import OrbitHints
import PartitionRelabel

/-! The actual 40,320 permutation indices, using the verifier's byte table.
Every table entry is interpreted with the same dimensions and offsets as the
independent replay in OrbitHints. -/
namespace N8Audit.PartitionRelabel
abbrev AtlasIndex := Fin 40320

def markRows := ((OrbitHints.perms 8 (List.range 8)).map List.toArray).toArray

def inverseRows : Array (Array Nat) := markRows.map fun row => Id.run do
  let mut inv := Array.replicate 8 8
  for i in [:8] do inv := inv.set! row[i]! i
  return inv

def idxMark (r : AtlasIndex) (x : Mark) : Mark :=
  ⟨(markRows[r.val]!)[x.val]! % 8, Nat.mod_lt _ (by decide)⟩

def invMark (r : AtlasIndex) (x : Mark) : Mark :=
  ⟨(inverseRows[r.val]!)[x.val]! % 8, Nat.mod_lt _ (by decide)⟩

def rawLabel (r : AtlasIndex) (d : Label) : Nat := OrbitHints.act OrbitHints.action r.val d.val

def idxLabel (r : AtlasIndex) (d : Label) : Label :=
  ⟨rawLabel r d % 119,Nat.mod_lt _ (by decide)⟩

def goodReference (r : AtlasIndex) (d : Label) (x : Mark) : Bool :=
  separated (idxLabel r d) (idxMark r x) (idxMark r 7) == separated d x 7
end N8Audit.PartitionRelabel
