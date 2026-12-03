import FrontierChunk000
import FrontierChunk001
import FrontierChunk002
import FrontierChunk003
import FrontierChunk004
import FrontierChunk005
import FrontierChunk006
import FrontierChunk007
import FrontierChunk008
import FrontierChunk009
import FrontierChunk010
import FrontierChunk011
import FrontierChunk012
import FrontierChunk013
import FrontierChunk014
import FrontierChunk015
import FrontierChunk016
import FrontierChunk017
import FrontierChunk018
import FrontierChunk019
import FrontierChunk020
import FrontierChunk021
import FrontierChunk022
import FrontierChunk023
import FrontierChunk024
import FrontierChunk025
import FrontierChunk026
import FrontierChunk027
import FrontierChunk028
import FrontierChunk029
import FrontierChunk030
import FrontierChunk031
import FrontierChunk032
import FrontierChunk033
import FrontierChunk034
import FrontierChunk035
import FrontierChunk036
import FrontierChunk037
import FrontierChunk038
import FrontierChunk039
import FrontierChunk040
import FrontierChunk041
import FrontierChunk042
import FrontierChunk043
import FrontierChunk044
import FrontierChunk045
import FrontierChunk046
import FrontierChunk047
import FrontierChunk048
import FrontierChunk049
namespace N8Audit

/-- Membership of a labelled row among the 13 published canonical frontiers. -/
def inArchivedFrontier (C : Finset Label) : Prop :=
  (∃ i : Fin 3, C = asCell (row FrontierChunk000.bytes 1 i)) ∨
  (∃ i : Fin 14, C = asCell (row FrontierChunk001.bytes 2 i)) ∨
  (∃ i : Fin 93, C = asCell (row FrontierChunk002.bytes 3 i)) ∨
  (∃ i : Fin 835, C = asCell (row FrontierChunk003.bytes 4 i)) ∨
  (∃ i : Fin 9121, C = asCell (row FrontierChunk004.bytes 5 i)) ∨
  (∃ i : Fin 109660, C = asCell (row FrontierChunk005.bytes 6 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk006.bytes 7 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk007.bytes 7 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk008.bytes 7 i)) ∨
  (∃ i : Fin 97444, C = asCell (row FrontierChunk009.bytes 7 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk010.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk011.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk012.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk013.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk014.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk015.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk016.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk017.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk018.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk019.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk020.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk021.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk022.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk023.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk024.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk025.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk026.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk027.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk028.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk029.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk030.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk031.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk032.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk033.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk034.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk035.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk036.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk037.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk038.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk039.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk040.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk041.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk042.bytes 8 i)) ∨
  (∃ i : Fin 400000, C = asCell (row FrontierChunk043.bytes 8 i)) ∨
  (∃ i : Fin 373757, C = asCell (row FrontierChunk044.bytes 8 i)) ∨
  (∃ i : Fin 109166, C = asCell (row FrontierChunk045.bytes 9 i)) ∨
  (∃ i : Fin 790, C = asCell (row FrontierChunk046.bytes 10 i)) ∨
  (∃ i : Fin 74, C = asCell (row FrontierChunk047.bytes 11 i)) ∨
  (∃ i : Fin 14, C = asCell (row FrontierChunk048.bytes 12 i)) ∨
  (∃ i : Fin 0, C = asCell (row FrontierChunk049.bytes 13 i))

-- Empty size-thirteen contributes an empty Fin 0.
theorem archived_count : 3 + 14 + 93 + 835 + 9121 + 109660 + 400000 + 400000 + 400000 + 97444 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 400000 + 373757 + 109166 + 790 + 74 + 14 + 0 = 15500971 := by decide

/-- Realizable designs are excluded even on proper subsets of every archived row.
The coefficient field is arbitrary, and in particular may be the real numbers. -/
theorem no_design_on_archived_frontiers {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {C : Finset Label} (h : inArchivedFrontier C) :
    ¬ supports C R := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk000.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk001.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk002.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk003.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk004.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk005.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk006.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk007.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk008.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk009.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk010.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk011.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk012.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk013.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk014.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk015.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk016.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk017.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk018.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk019.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk020.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk021.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk022.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk023.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk024.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk025.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk026.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk027.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk028.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk029.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk030.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk031.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk032.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk033.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk034.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk035.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk036.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk037.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk038.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk039.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk040.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk041.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk042.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk043.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk044.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk045.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk046.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk047.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk048.checked _ i.isLt
  · obtain ⟨i,rfl⟩ := h
    exact stage_sound FrontierChunk049.checked _ i.isLt

theorem archived_rows_checked {C : Finset Label} (h : inArchivedFrontier C) :
    ∃ ds : List Nat, C = asCell ds ∧ archiveCheck ds = true := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk000.bytes 1 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk000.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk001.bytes 2 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk001.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk002.bytes 3 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk002.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk003.bytes 4 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk003.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk004.bytes 5 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk004.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk005.bytes 6 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk005.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk006.bytes 7 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk006.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk007.bytes 7 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk007.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk008.bytes 7 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk008.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk009.bytes 7 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk009.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk010.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk010.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk011.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk011.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk012.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk012.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk013.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk013.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk014.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk014.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk015.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk015.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk016.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk016.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk017.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk017.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk018.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk018.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk019.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk019.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk020.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk020.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk021.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk021.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk022.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk022.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk023.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk023.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk024.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk024.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk025.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk025.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk026.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk026.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk027.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk027.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk028.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk028.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk029.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk029.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk030.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk030.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk031.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk031.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk032.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk032.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk033.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk033.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk034.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk034.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk035.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk035.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk036.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk036.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk037.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk037.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk038.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk038.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk039.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk039.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk040.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk040.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk041.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk041.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk042.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk042.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk043.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk043.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk044.bytes 8 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk044.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk045.bytes 9 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk045.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk046.bytes 10 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk046.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk047.bytes 11 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk047.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk048.bytes 12 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk048.checked).2 i.val i.isLt⟩
  · obtain ⟨i,rfl⟩ := h
    exact ⟨row FrontierChunk049.bytes 13 i.val, rfl,
      every_sound ((Bool.and_eq_true _ _).mp FrontierChunk049.checked).2 i.val i.isLt⟩
#print axioms no_design_on_archived_frontiers
end N8Audit
