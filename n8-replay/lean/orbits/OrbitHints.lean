import Std

/-! Native finite replay of the S8 coverage needed for the exclusion proof.
Transporters are untrusted hints. The verifier independently constructs all
40320 permutations, verifies stabilizer completeness by restriction to a
deletion, and reconstructs orbit incidence in the representative's own labels.
The only certificate generators used here are external to the checker. -/
namespace OrbitHints

def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (choose k xs).map (x :: ·) ++ choose (k+1) xs

def perms : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun i => (perms n (xs.erase i)).map (i :: ·)

def action : ByteArray := Id.run do
  let sides := [2,3,4,5,6].flatMap fun k => choose k (List.range 7)
  let mk := fun (s : List Nat) => s.foldl (fun b i => b ||| 2^i) 0
  let mut lookup := Array.replicate 256 (255 : UInt8)
  for (s,i) in sides.zipIdx do
    lookup := (lookup.set! (mk s) i.toUInt8).set! (255-mk s) i.toUInt8
  let mut act := ByteArray.emptyWithCapacity (40320*119)
  for p in perms 8 (List.range 8) do
    let bits := (p.map (fun i => 2^i : Nat → Nat)).toArray
    for s in sides do
      let mask := s.foldl (fun b i => b ||| bits[i]!) 0
      act := act.push lookup[mask]!
  return act

def counts := #[1,3,14,93,835,9121,109660,1297444,13973757,109166,790,74,14,0]
def criticals := #[0,0,0,5,7,12,55,225,733,2839,41,9,1,2]
def pad (k : Nat) : String := (if k < 10 then "00" else "0")++toString k
def stage (k : Nat) := if k == 0 then "initial" else "size-"++pad k

@[inline] def u16 (a : ByteArray) (i : Nat) := a[i]!.toNat + 256*a[i+1]!.toNat
@[inline] def u32 (a : ByteArray) (i : Nat) := u16 a i + 65536*u16 a (i+2)
@[inline] def u64 (a : ByteArray) (i : Nat) : UInt64 :=
  (u32 a i).toUInt64 ||| ((u32 a (i+4)).toUInt64 <<< 32)
@[inline] def has (lo hi : UInt64) (d : Nat) : Bool :=
  (if d < 64 then lo else hi) &&& (1 <<< (d%64).toUInt64) != 0

def readExact (f : System.FilePath) (n : Nat) : IO ByteArray := do
  let a ← IO.FS.readBinFile f
  unless a.size == n do throw (IO.userError s!"Wrong file length {f}, {a.size}, expected {n}")
  return a

def npy (f : System.FilePath) (dtype shape : String) (nbytes : Nat) : IO ByteArray := do
  let a ← IO.FS.readBinFile f
  unless a.size >= 10 && (a.extract 0 8).data == #[147,78,85,77,80,89,1,0] do
    throw (IO.userError s!"Bad NPY magic/version {f}")
  let h := 10 + u16 a 8
  let tag := "{'descr': '" ++ dtype ++ "', 'fortran_order': False, 'shape': (" ++ shape ++ "), }"
  unless h <= a.size && a.size == h+nbytes && (String.fromUTF8? (a.extract 10 h)).map String.trim == some tag do
    throw (IO.userError s!"Unexpected NPY header {f}")
  return a.extract h a.size

structure Charts where
  index : ByteArray
  perm : ByteArray
structure Autos where
  offsets : ByteArray
  elements : ByteArray
@[inline] def loA (s : Autos) (i : Nat) := u32 s.offsets (4*i)
@[inline] def elA (s : Autos) (i : Nat) := u16 s.elements (2*i)
@[inline] def face (c : Charts) (i : Nat) := u32 c.index (4*i)
@[inline] def tr (c : Charts) (i : Nat) := u16 c.perm (2*i)
@[inline] def act (a : ByteArray) (p d : Nat) := a[p*119+d]!.toNat

def readCharts (cache : System.FilePath) (key : String) (n : Nat) : IO Charts := do
  return ⟨← readExact (cache/(key++".idx")) (4*n), ← readExact (cache/(key++".perm")) (2*n)⟩
def readAutos (cache : System.FilePath) (k n : Nat) : IO Autos := do
  let offsets ← readExact (cache/(pad k++".off")) (4*(n+1))
  unless u32 offsets 0 == 0 do throw (IO.userError "Initial stabilizer offset")
  let items ← readExact (cache/(pad k++".aut")) (2*u32 offsets (4*n))
  return ⟨offsets,items⟩

/-- Tags on (parent, label) are 0 absent, 253 a member of the parent itself,
254 certified critical, 255 a never-deleted frontier child, otherwise its wave. -/
def seedAtlas (blank prev : ByteArray) (n k : Nat) : Except String ByteArray := do
  for i in [:blank.size] do
    if blank[i]! != 0 then throw "Nonzero blank atlas"
  let mut atlas := blank
  for i in [:n] do
    for t in [:k] do
      let d := prev[i*k+t]!.toNat
      if d>=119 then throw "Invalid previous cell"
      atlas := atlas.set! (119*i+d) 253
  return atlas

@[noinline] def registerOne (k i prevN : Nat) (isCritical : Bool) (a cells wave : ByteArray)
    (chart : Charts) (prevAutos autos : Autos) (atlas : ByteArray) : Except String (Array Nat × UInt8) := do
  let row := i*k
  let mut lo : UInt64 := 0
  let mut hi : UInt64 := 0
  for t in [:k] do
    let d := cells[row+t]!.toNat
    if d>=119 || (t>0 && cells[row+t-1]! >= cells[row+t]!) then throw "Unsorted cell"
    if d<64 then lo := lo ||| (1 <<< d.toUInt64) else hi := hi ||| (1 <<< (d-64).toUInt64)
  let f0 := face chart row
  let g0 := tr chart row
  if f0>=prevN || g0>=40320 then throw "Bad first chart"
  let d0 := act a g0 cells[row]!.toNat
  let mut order := 0
  let mut slots := Array.emptyWithCapacity (k+3)
  for j in [:k] do
    let fj := face chart (row+j)
    let g := tr chart (row+j)
    if fj>=prevN || g>=40320 then throw "Bad chart index"
    let base :=  119*fj
    for t in [:k] do
      if t != j && atlas[base+act a g cells[row+t]!.toNat]! != 253 then
        throw s!"Transporter fails at {k}/{i}/{j}"
    let d := act a g cells[row+j]!.toNat
    for z in [loA prevAutos fj:loA prevAutos (fj+1)] do
      let h := elA prevAutos z
      let p := base + act a h d
      if atlas[p]! != 0 then throw s!"Duplicate child orbit at {k}/{i}/{j}"
      slots := slots.push p
      if fj==f0 && act a h d0 == d then order := order+1
  if !isCritical then
    let b := loA autos i
    let e := loA autos (i+1)
    if b >= e || e > autos.elements.size/2 || e-b != order then throw s!"Stabilizer order {k}/{i}"
    let mut prior := 0
    for u in [b:e] do
      let g := elA autos u
      if g >= 40320 || (u>b && g<=prior) then throw "Invalid or duplicate stabilizer element"
      prior := g
      if g==0 then continue
      for t in [:k] do
        if !has lo hi (act a g cells[row+t]!.toNat) then throw "Invalid stabilizer element"
  let w := if isCritical then 254 else if wave[i]! == 0 then 255 else wave[i]!
  if !isCritical && w != 255 && w>=128 then throw "Unexpected wave code"
  return (slots,w)

def register (k n prevN : Nat) (isCritical : Bool) (a cells wave : ByteArray)
    (chart : Charts) (prevAutos autos : Autos) (start : ByteArray) : Except String ByteArray :=
  let rec loop (left i : Nat) (atlas : ByteArray) : Except String ByteArray :=
    match left with
    | 0 => .ok atlas
    | m+1 =>
      match registerOne k i prevN isCritical a cells wave chart prevAutos autos atlas with
      | .error msg => .error msg
      | .ok (slots,w) => loop m (i+1) (slots.foldl (fun tab pos => tab.set! pos w) atlas)
  loop n 0 start

def getCells (run : System.FilePath) (k n : Nat) (file : String) : IO ByteArray := do
  npy (run/stage k/(file++".npy")) "|u1" (toString n++", "++toString k) (n*k)
def getWave (root : System.FilePath) (k n : Nat) : IO ByteArray := do
  if n == 0 then return ByteArray.empty
  npy (root/("wave-"++pad k++".npy")) "|u1" (toString n++",") n

def asIO {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error msg => throw (IO.userError msg)

def buildAtlas (run waves cache : System.FilePath) (k : Nat) (a : ByteArray) : IO Unit := do
  let n := counts[k]!; let f := counts[k-1]!; let nc := criticals[k]!
  let prev ← getCells run (k-1) f "frontier"
  let fs ← readAutos cache (k-1) f
  if k==1 then
    unless loA fs 1 == 40320 do throw (IO.userError "Empty stabilizer size")
    for i in [:40320] do unless elA fs i == i do throw (IO.userError "Empty stabilizer")
  let cs ← readAutos cache k n
  let blank ← readExact (cache/(pad k++".blank")) (119*f)
  IO.eprintln s!"Seeding at {k}"
  let atlas ← asIO (seedAtlas blank prev f (k-1))
  let ps ← getCells run k n "frontier"; let ch ← readCharts cache (pad k) (k*n)
  let w ← getWave waves k n
  IO.eprintln s!"Registering at {k}"
  let atlas ← asIO (register k n f false a ps w ch fs cs atlas)
  IO.eprintln s!"Validating criticals at {k}"
  let crit ← getCells run k nc "critical"; let cc ← readCharts cache (pad k++"c") (k*nc)
  IO.eprintln s!"Registering at {k}"
  let atlas ← asIO (register k nc f true a crit ByteArray.empty cc fs cs atlas)
  IO.FS.writeBinFile (cache/(pad k++".atlas")) atlas
  IO.println s!"Validated {n} frontier and {nc} critical orbits at size {k}, including all frontier stabilizers."

@[noinline] def checkRow (k i : Nat) (a earlier later waves extras : ByteArray) (ch : Charts) : Except String Bool := do
  let w := if waves[i]! == 0 then (255 : UInt8) else waves[i]!
  let lo := u64 extras (i*16); let hi := u64 extras (i*16+8)
  -- Precompute the k chart row addresses in the two input tables.
  let mut addresses := Array.emptyWithCapacity k
  for j in [:k] do
    addresses := addresses.push (119*face ch (i*k+j),119*tr ch (i*k+j))
  for d in [:119] do
    let tag := later[119*i+d]!
    if tag==253 || tag==254 then
      if w != 255 && has lo hi d then throw "Recorded extra is a member or a critical child"
      continue
    let recorded := if w==255 then tag>0 else has lo hi d
    -- For every omission supply a missing or previously deleted sibling.
    -- Exact equality is also tested, including any retained edge.
    let mut available := true
    for (f,g) in addresses do
      let p := earlier[f+a[g+d]!.toNat]!
      if p==253 then throw "Chart maps an extension to a face member"
      if p==254 || p<w then
        available := false
        break
    if available != recorded then throw s!"Available-label mask differs at {k}/{i}/{d}"
    if w != 255 && tag>0 then throw "Published child of a dead parent"
  return (w != 255)

def checkWaves (k : Nat) (a earlier later waves extras : ByteArray) (ch : Charts)
    (beginRow endRow : Nat) : Except String (Nat × Nat) := Id.run do
  let mut dead := 0; let mut live := 0
  for i in [beginRow:endRow] do
    match checkRow k i a earlier later waves extras ch with
    | .error m => return .error m
    | .ok true => dead := dead+1
    | .ok false => live := live+1
  return .ok (dead,live)

def prune (waves cache : System.FilePath) (k : Nat) (a : ByteArray) (b e : Nat) : IO Unit := do
  let n := counts[k]!
  let f := counts[k-1]!
  let later ← readExact (cache/(pad (k+1)++".atlas")) (119*n)
  if k==0 then
    for d in [:119] do unless later[d]! == 255 || later[d]! == 254 do throw (IO.userError "Seed omissions")
    IO.println "Validated all 119 initial extensions."; return
  let w ← getWave waves k n
  let ex ← npy (waves/("extra-"++pad k++".npy")) "<u8" (toString n++", 2") (16*n)
  let earlier ← readExact (cache/(pad k++".atlas")) (119*f)
  let ch ← readCharts cache (pad k) (k*n)
  let (dead,live) ← asIO (checkWaves k a earlier later w ex ch b (min n e))
  IO.println s!"Validated waves at parent size {k}, rows [{b},{min n e}), dead={dead}, live={live}."

def run (args : List String) : IO Unit := do
  let mode::run::waves::cache::ks::rest := args | throw (IO.userError "Expected atlas|prune RUN WAVES CACHE K [FIRST END]")
  let some k := ks.toNat? | throw (IO.userError "Invalid stage")
  let a := action
  unless a.size==119*40320 do throw (IO.userError "Action size")
  if mode=="atlas" && k>=1 && k<=13 then buildAtlas run waves cache k a
  else if mode=="prune" && k<=12 then
    prune waves cache k a (((rest[0]?).bind String.toNat?).getD 0)
                          (((rest[1]?).bind String.toNat?).getD counts[k]!)
  else throw (IO.userError "Invalid operation")

end OrbitHints
def main := OrbitHints.run
