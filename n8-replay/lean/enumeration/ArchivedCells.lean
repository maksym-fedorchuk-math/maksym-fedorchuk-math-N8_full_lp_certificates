import FrontierSemantics
import Std.Data.HashMap

/-! A verified predicate on a single row of the published frontier, with a
fast untrusted choice of certificate. Every selected certificate is checked
on that exact row. The proof does not assume that the search for it is sound. -/
namespace N8Audit
open Lean
open scoped BigOperators

structure CertRow where
  cell : List Nat
  z : List Int
  deriving FromJson, Inhabited

def records : List CertRow :=
  match Json.parse (include_str "frontier-separators.json") with
  | .ok j => (fromJson? j : Except String (List CertRow)).toOption.getD []
  | .error _ => []

def zfun (v : List Int) (p : PairAtMark) : ℤ := v.getD p.val 0

def validPositive (ds : List Nat) (z : List Int) : Bool :=
  z.length == 21 && decide ((∑ p : PairAtMark, zfun z p) = 0) &&
    ds.all fun d => decide (0 < score (zfun z) d 7)

set_option maxRecDepth 100000 in
theorem certificates_agree : records.length = 2426 ∧
    (records.all fun w => validPositive w.cell w.z) = true := by native_decide

def lookup : Std.HashMap (List Nat) (List Int) :=
  records.foldl (fun m w => m.insert w.cell w.z) {}

def maskTable : Array (Array UInt32) :=
  ((List.range 8).map fun t =>
    ((List.range 119).map fun d =>
      (List.range 21).foldl (fun mask p => if hits d t p then
        mask ||| ((1 : UInt32) <<< p.toUInt32) else mask) 0).toArray).toArray

def fastHit (d t p : Nat) : Bool :=
  ((maskTable[t]![d]! >>> p.toUInt32) &&& 1) != 0

theorem correctBit : ∀ (d : Label) (t : Mark) (p : PairAtMark),
    fastHit d.val t.val p.val = hits d.val t.val p.val := by native_decide

inductive Reason where
  | missing (t : Mark) (p : PairAtMark)
  | positive (z : List Int)
  | unknown
  deriving Inhabited

def findReason (ds : List Nat) : Reason := Id.run do
  for t in [:8] do
    let table := maskTable[t]!
    let mask := ds.foldl (fun s d => s ||| table[d]!) 0
    if mask != (0x1fffff : UInt32) then
      for p in [:21] do
        if (mask &&& ((1 : UInt32) <<< p.toUInt32)) == 0 then
          return .missing (Fin.ofNat' 8 t) (Fin.ofNat' 21 p)
  if let some z := lookup[ds]? then return .positive z
  return .unknown

def accepts (ds : List Nat) (r : Reason) : Bool :=
  match r with
  | .unknown => false
  | .missing t p => ds.all fun d => !fastHit d t.val p.val
  | .positive z => validPositive ds z

def archiveCheck (ds : List Nat) : Bool := accepts ds (findReason ds)

def asCell (ds : List Nat) : Finset Label := Finset.univ.filter fun d => d.val ∈ ds

theorem mem_asCell {d : Label} {ds : List Nat} : d ∈ asCell ds ↔ d.val ∈ ds := by simp [asCell]

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem accepted_sound (ds : List Nat) (r : Reason) (h : accepts ds r = true) :
    ¬ supports (asCell ds) R := by
  cases r with
  | unknown => simp [accepts] at h
  | missing t p =>
    intro ha
    obtain ⟨d,hd,hp⟩ := effective_covers ha t p
    have h' := List.all_eq_true.mp h d.val (mem_asCell.mp hd)
    rw [← correctBit d t p] at hp
    simp [hp] at h'
  | positive z =>
    simp [accepts,validPositive, Bool.and_eq_true, List.all_eq_true] at h
    exact separator_excludes 7 (zfun z) h.1.2 (fun d hd => h.2 d.val (mem_asCell.mp hd))

theorem archiveCheck_sound (ds : List Nat) (h : archiveCheck ds = true) :
    ¬ supports (asCell ds) R := accepted_sound ds _ h

/-- Tail-recursive exact universal Boolean; never materializes a list of millions
of row indices. Reading the storage order backwards preserves the proposition. -/
def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if p n then every p n else false

theorem every_sound {p : Nat → Bool} {n : Nat} (h : every p n = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    by_cases hp : p n = true
    · have rest : every p n = true := by simpa [every,hp] using h
      intro i hi
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | prev
      · exact hp
      · exact ih rest i prev
    · simp [every,hp] at h

/-- Embedded payloads use one ASCII character per partition, shifted by one
to avoid NUL in text representations. No row delimiters, reordering, or padding. -/
def row (a : ByteArray) (k i : Nat) : List Nat :=
  (List.range k).map fun j => (a[i*k+j]!.toNat - 1)

def stageOK (a : ByteArray) (n k : Nat) : Bool :=
  a.size == n*k && every (fun i => archiveCheck (row a k i)) n

theorem stage_sound {a : ByteArray} {n k : Nat} (h : stageOK a n k = true) (i : Nat) (hi : i < n) :
    ¬ supports (asCell (row a k i)) R := by
  exact archiveCheck_sound _ (every_sound ((Bool.and_eq_true _ _).mp h).2 i hi)

#print axioms accepted_sound
#print axioms stage_sound
end N8Audit
