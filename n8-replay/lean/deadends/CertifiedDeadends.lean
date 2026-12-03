import DeadTableChecked
import DeadChunk000
import DeadChunk001
import DeadChunk002
import DeadChunk003
import DeadChunk004
import DeadChunk005
import DeadChunk006
import DeadChunk007
import DeadChunk008
import DeadChunk009
import DeadChunk010
import DeadChunk011
import DeadChunk012
import DeadChunk013
import DeadChunk014
import DeadChunk015
import DeadChunk016
import DeadChunk017
import DeadChunk018
import DeadChunk019
import DeadChunk020
import DeadChunk021
import DeadChunk022
import DeadChunk023
import DeadChunk024
import DeadChunk025
import DeadChunk026
import DeadChunk027
import DeadChunk028
import DeadChunk029
import DeadChunk030
import DeadChunk031
import DeadChunk032
import DeadChunk033
import DeadChunk034
import DeadChunk035
import DeadChunk036
import DeadChunk037
import DeadChunk038
import DeadChunk039
import DeadChunk040

namespace N8Audit.DeadArchive
/-- The original stage, original row index and original positive, one-based
SQLite wave are retained when the dead rows are collected into literal chunks. -/
def contains (k : Nat) (r : Entry) : Prop :=
  (k = 6 ∧ ∃ i : Fin 12, r = entry DeadChunk000.bytes 6 i.val) ∨
  (k = 7 ∧ ∃ i : Fin 343, r = entry DeadChunk001.bytes 7 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk002.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk003.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk004.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk005.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk006.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk007.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk008.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk009.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk010.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk011.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk012.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk013.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk014.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk015.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk016.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk017.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk018.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk019.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk020.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk021.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk022.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk023.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk024.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk025.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk026.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk027.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk028.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk029.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk030.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk031.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk032.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk033.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk034.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 400000, r = entry DeadChunk035.bytes 8 i.val) ∨
  (k = 8 ∧ ∃ i : Fin 300790, r = entry DeadChunk036.bytes 8 i.val) ∨
  (k = 9 ∧ ∃ i : Fin 107481, r = entry DeadChunk037.bytes 9 i.val) ∨
  (k = 10 ∧ ∃ i : Fin 547, r = entry DeadChunk038.bytes 10 i.val) ∨
  (k = 11 ∧ ∃ i : Fin 5, r = entry DeadChunk039.bytes 11 i.val) ∨
  (k = 12 ∧ ∃ i : Fin 14, r = entry DeadChunk040.bytes 12 i.val)

theorem checked_at {k : Nat} {r : Entry} (h : contains k r) : good signs r 688307 = true := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk000.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk001.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk002.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk003.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk004.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk005.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk006.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk007.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk008.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk009.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk010.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk011.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk012.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk013.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk014.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk015.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk016.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk017.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk018.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk019.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk020.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk021.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk022.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk023.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk024.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk025.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk026.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk027.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk028.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk029.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk030.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk031.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk032.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk033.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk034.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk035.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk036.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk037.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk038.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk039.checked).2 i i.isLt
  · obtain ⟨_,i,rfl⟩ := h
    exact every_sound ((Bool.and_eq_true _ _).mp DeadChunk040.checked).2 i i.isLt

/-- The actual separator at each of the 14,009,192 original dead parents
is dual feasible on its recorded union and positive on a parent label. -/
theorem every_record_separates {k : Nat} {r : Entry} (h : contains k r) :
    sepOn (parent r) (parent r ∪ extras r) :=
  let ok := checked_at h
  record_sound ok (every_sound all_vectors r.vectorId (good_id ok))

theorem count : 12 + 343 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 300790 + 107481 + 547 + 5 + 14 = 14009192 := by decide

#print axioms every_record_separates
end N8Audit.DeadArchive
