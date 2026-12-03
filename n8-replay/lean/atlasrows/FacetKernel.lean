import Std

/-! Pure computations for the deletion chart check. No IO or external calls. -/
namespace Overnight.AtlasRows.FacetKernel

@[inline] def digit (b : ByteArray) (t : Nat) := b[t]!.toNat - 32
@[inline] def rowIndex (b : ByteArray) (r : Nat) : Nat :=
  let t:=7*r
  digit b t + 64*digit b (t+1) + 4096*digit b (t+2) + 262144*digit b (t+3)
@[inline] def permIndex (b : ByteArray) (r : Nat) : Nat :=
  let t:=7*r
  digit b (t+4) + 64*digit b (t+5) + 4096*digit b (t+6)
@[inline] def byteMember (b : ByteArray) (k i t : Nat) := b[i*k+t]!.toNat - 1
def localRow (b : ByteArray) (k i : Nat) := (List.range k).map (byteMember b k i)

def rawRow (a : Array ByteArray) (k i : Nat) : List Nat :=
  localRow a[i/400000]! k (i%400000)
def mask : List Nat → Nat
  | [] => 0
  | v::vs => (1 <<< v) ||| mask vs

def image (a : ByteArray) (p removed : Nat) : List Nat → Nat
  | [] => 0
  | v::vs => if v==removed then image a p removed vs else
      (1 <<< a[p*119+v]!.toNat) ||| image a p removed vs

def maskArray (previous : Array ByteArray) (k n : Nat) :=
  (Array.range n).map fun q => mask (rawRow previous k q)

def allRows (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | m+1 => if f m then allRows f m else false

def checkLocal (a c ch : ByteArray) (pm : Array Nat) (k nprev offset : Nat) : Bool :=
  let ds:=localRow c k offset
  ds.all (·<119) && allRows (fun t =>
    let j:=offset*k+t
    let q:=rowIndex ch j
    let p:=permIndex ch j
    let removed:=byteMember c k offset t
    decide (q<nprev) && decide (p<40320) && (image a p removed ds == pm[q]!)) k

def checkRow (a : ByteArray) (current chart : Array ByteArray) (pm : Array Nat)
    (k nprev i : Nat) : Bool :=
  checkLocal a current[i/400000]! chart[i/400000]! pm k nprev (i%400000)

def block (a c ch : ByteArray) (previous : Array ByteArray) (k nprev count : Nat) : Bool :=
  let pm:=maskArray previous (k-1) nprev
  allRows (fun i => checkLocal a c ch pm k nprev i) count

theorem allRows_ok {f : Nat → Bool} {n : Nat} (h : allRows f n = true) {i : Nat}
    (hi : i<n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases H : f n = true
    · have m : allRows f n = true := by simpa [allRows,H] using h
      by_cases e : i=n
      · simpa [e] using H
      · exact ih m (by omega)
    · simp [allRows,H] at h

theorem mask_spec (ds : List Nat) (x : Nat) : (mask ds).testBit x = true ↔ x ∈ ds := by
  induction ds with
  | nil => simp [mask]
  | cons y ys ih =>
    simp only [mask,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem image_spec (a : ByteArray) (p removed x : Nat) (ds : List Nat) :
    (image a p removed ds).testBit x = true ↔
    ∃ d ∈ ds, d ≠ removed ∧ a[p*119+d]!.toNat=x := by
  induction ds with
  | nil => simp [image]
  | cons y ys ih =>
    by_cases H : y=removed
    · subst y; simp [image,ih]
    · simp [image,H,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,ih]

theorem maskArray_at (pr : Array ByteArray) (k n q : Nat) (hq : q<n) :
    (maskArray pr k n)[q]! = mask (rawRow pr k q) := by
  simp [maskArray,getElem!_pos, hq]

end Overnight.AtlasRows.FacetKernel
