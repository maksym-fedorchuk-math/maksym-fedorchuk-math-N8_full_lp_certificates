import RealWaves

/-! Sparse, reflected tests of the original strong-deadend witnesses. Division
by the archived denominator is unnecessary: all certificates supplied integer
coordinates. Labels 0..118 and root 7 use the same geometry as the frontier. -/
namespace N8Audit.DeadArchive
open scoped BigOperators

/-- Little-endian bytes carrying base-64 digits shifted up by one. -/
def packed (a : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (a[off]!.toNat - 1) + 64 * packed a (off+1) n

def coeff (a : ByteArray) (i : Nat) (j : Fin 20) : ℤ :=
  (packed a (40*i+2*j.val) 2 : ℤ) - 1024

def pairs (d : Label) : Finset PairAtMark :=
  Finset.univ.filter (fun p => hits d.val 7 p.val)

def pairTbl : Array (Finset PairAtMark) := .ofFn pairs

def fastPairs (d : Label) : Finset PairAtMark := pairTbl[d.val]!

theorem fastPairs_eq (d : Label) : fastPairs d = pairs d := by
  native_decide +revert

def fastScore (z : Array ℤ) (d : Label) : ℤ := ∑ p ∈ fastPairs d, z[p.val]!

theorem fastScore_eq (z : PairAtMark → ℤ) (d : Label) :
    fastScore (Array.ofFn z) d = score z d.val 7 := by
  simp only [fastScore,fastPairs_eq,pairs,score,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : hits d.val 7 p.val
  · simp only [N,h,if_true,one_mul]
    rw [getElem!_pos]
    · simp
    · simp
  · simp [N,h]

def neg (a : ByteArray) (i : Nat) : Nat := packed a (40*i) 20
def pos (a : ByteArray) (i : Nat) : Nat := packed a (40*i+20) 20

def vectorOK (z s : ByteArray) (i : Nat) : Bool :=
  let v := Array.ofFn (fromLastPair (coeff z i))
  let n := neg s i
  let p := pos s i
  decide (∀ d : Label, let val := fastScore v d
    n.testBit d.val = decide (val < 0) ∧ p.testBit d.val = decide (0 < val))

theorem sign_sound {z s : ByteArray} {i : Nat} (ok : vectorOK z s i = true) (d : Label) :
    (neg s i).testBit d.val = decide (score (fromLastPair (coeff z i)) d.val 7 < 0) ∧
    (pos s i).testBit d.val = decide (0 < score (fromLastPair (coeff z i)) d.val 7) := by
  unfold vectorOK at ok
  rw [decide_eq_true_eq] at ok
  simpa only [fastScore_eq] using ok d

structure Entry where
  sourceIndex : Nat
  wave : Nat
  vectorId : Nat
  labels : List Label
  extras : Nat
  deriving Inhabited

def entry (a : ByteArray) (k i : Nat) : Entry :=
  let off := (29+k)*i
  ⟨packed a off 4, a[off+4]!.toNat-1, packed a (off+5) 4,
    (List.range k).map (fun j => Fin.ofNat' 119 (a[off+9+j]!.toNat-1)),
    packed a (off+9+k) 20⟩

def parent (r : Entry) : Finset Label := r.labels.toFinset
def extras (r : Entry) : Finset Label := Finset.univ.filter (fun d => r.extras.testBit d.val)

def good (s : ByteArray) (r : Entry) (num : Nat) : Bool :=
  let n := neg s r.vectorId
  let p := pos s r.vectorId
  r.vectorId < num && r.wave > 0 && (r.extras &&& n) == 0 &&
    (r.labels.all fun d => !(n.testBit d.val)) && (r.labels.any fun d => p.testBit d.val)

theorem good_id {s : ByteArray} {r : Entry} {num : Nat} (h : good s r num = true) :
    r.vectorId < num := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem record_sound {s z : ByteArray} {r : Entry} {num : Nat}
    (h : good s r num = true) (v : vectorOK z s r.vectorId = true) :
    sepOn (parent r) (parent r ∪ extras r) := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨7,fromLastPair (coeff z r.vectorId),fromLastPair_zero _,?_,?_⟩
  · intro d hd
    have hn : (neg s r.vectorId).testBit d.val = false := by
      rcases Finset.mem_union.mp hd with hp | he
      · have hh := List.all_eq_true.mp h.1.2 d (List.mem_toFinset.mp hp)
        simpa using hh
      · have hbit := congrArg (fun x : Nat => x.testBit d.val) h.1.1.2
        have hb : r.extras.testBit d.val = true := (Finset.mem_filter.mp he).2
        simpa [Nat.testBit_and,hb] using hbit
    rw [(sign_sound v d).1] at hn
    simpa using hn
  · obtain ⟨d,hd,hp⟩ := List.any_eq_true.mp h.2
    refine ⟨d,List.mem_toFinset.mpr hd,?_⟩
    rwa [(sign_sound v d).2,decide_eq_true_eq] at hp

def allGood (a s : ByteArray) (k num count : Nat) : Bool :=
  a.size == (29+k)*count && every (fun i => good s (entry a k i) num) count

end N8Audit.DeadArchive
