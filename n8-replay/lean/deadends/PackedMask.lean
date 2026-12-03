import DeadSemantics

namespace N8Audit.DeadArchive

/-- The low six bits of each supplied digit, in little-endian order. -/
def packedFrom (f : Nat → Nat) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f off % 64 + 64 * packedFrom f (off+1) n

theorem packedFrom_bit (f : Nat → Nat) (off n j : Nat) (h : j < 6*n) :
    (packedFrom f off n).testBit j = (f (off+j/6)).testBit (j%6) := by
  induction n generalizing off j with
  | zero => omega
  | succ n ih =>
    have b : f off % 64 < 2^6 := Nat.mod_lt _ (by decide)
    rw [packedFrom, Nat.add_comm]
    change (2^6 * packedFrom f (off+1) n + f off%64).testBit j = _
    rw [Nat.testBit_two_pow_mul_add _ b]
    by_cases small : j<6
    · simp only [if_pos small,Nat.div_eq_of_lt small,Nat.add_zero,Nat.mod_eq_of_lt small]
      rw [Nat.testBit_mod_two_pow (f off) 6 j]
      simp [small]
    · simp only [if_neg small]
      rw [ih (off+1) (j-6) (by omega)]
      have a : off+1+(j-6)/6 = off+j/6 := by omega
      have b' : (j-6)%6 = j%6 := by omega
      simp only [a,b']

def packedFn (f : Nat → Nat) := packedFrom f 0

theorem packedFn_bit (f : Nat → Nat) (n j : Nat) (h : j<6*n) :
    (packedFn f n).testBit j = (f (j/6)).testBit (j%6) := by
  simpa [packedFn] using packedFrom_bit f 0 n j h

end N8Audit.DeadArchive
