import CertifiedFrontiers
import FrontierShapeLib
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Chain
/-! The row ordering and the literal bytes are exactly those of the certified
frontier chunks. Each payload code is one plus the zero-based partition ID. -/
namespace Overnight.AtlasRows
open N8Audit

def counts : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 14
  | 3 => 93
  | 4 => 835
  | 5 => 9121
  | 6 => 109660
  | 7 => 1297444
  | 8 => 13973757
  | 9 => 109166
  | 10 => 790
  | 11 => 74
  | 12 => 14
  | 13 => 0
  | _ => 0

def stageChunks : Nat → Array ByteArray
  | 0 => #[ByteArray.empty]
  | 1 => #[FrontierChunk000.bytes]
  | 2 => #[FrontierChunk001.bytes]
  | 3 => #[FrontierChunk002.bytes]
  | 4 => #[FrontierChunk003.bytes]
  | 5 => #[FrontierChunk004.bytes]
  | 6 => #[FrontierChunk005.bytes]
  | 7 => #[FrontierChunk006.bytes, FrontierChunk007.bytes, FrontierChunk008.bytes, FrontierChunk009.bytes]
  | 8 => #[FrontierChunk010.bytes, FrontierChunk011.bytes, FrontierChunk012.bytes, FrontierChunk013.bytes, FrontierChunk014.bytes, FrontierChunk015.bytes, FrontierChunk016.bytes, FrontierChunk017.bytes, FrontierChunk018.bytes, FrontierChunk019.bytes, FrontierChunk020.bytes, FrontierChunk021.bytes, FrontierChunk022.bytes, FrontierChunk023.bytes, FrontierChunk024.bytes, FrontierChunk025.bytes, FrontierChunk026.bytes, FrontierChunk027.bytes, FrontierChunk028.bytes, FrontierChunk029.bytes, FrontierChunk030.bytes, FrontierChunk031.bytes, FrontierChunk032.bytes, FrontierChunk033.bytes, FrontierChunk034.bytes, FrontierChunk035.bytes, FrontierChunk036.bytes, FrontierChunk037.bytes, FrontierChunk038.bytes, FrontierChunk039.bytes, FrontierChunk040.bytes, FrontierChunk041.bytes, FrontierChunk042.bytes, FrontierChunk043.bytes, FrontierChunk044.bytes]
  | 9 => #[FrontierChunk045.bytes]
  | 10 => #[FrontierChunk046.bytes]
  | 11 => #[FrontierChunk047.bytes]
  | 12 => #[FrontierChunk048.bytes]
  | 13 => #[FrontierChunk049.bytes]
  | _ => #[]

def rowBytes (k i : Nat) := (stageChunks k)[i / 400000]!
@[inline] def memberAt (k i j : Nat) := (rowBytes k i)[(i % 400000)*k+j]!.toNat - 1

@[simp] theorem memberAt_eq (k i j : Nat) : memberAt k i j =
    (rowBytes k i)[(i % 400000)*k+j]!.toNat - 1 := rfl

def rowAt (k i : Nat) := N8Audit.row (rowBytes k i) k (i % 400000)
def cellAt (k i : Nat) := asCell (rowAt k i)

theorem rowAt_eq_map (k i : Nat) : rowAt k i = (List.range k).map (memberAt k i) := rfl

@[simp] theorem rowAt_length (k i : Nat) : (rowAt k i).length = k := by simp [rowAt_eq_map]

theorem mem_cellAt_iff {d : Label} (k i : Nat) :
    d ∈ cellAt k i ↔ ∃ j < k, memberAt k i j = d.val := by
  simp only [cellAt,mem_asCell,rowAt_eq_map,List.mem_map,List.mem_range]

@[simp] theorem seed : cellAt 0 0 = ∅ := by ext d; simp [mem_cellAt_iff]

/-- Byte-for-byte binding of the global indexing scheme to a local stage
index and the bound used in its archived no-design proof. -/
theorem archived_at {k i : Nat} (hk : 0 < k) (hi : i < counts k) :
    inArchivedFrontier (cellAt k i) := by
  have hk' : k ≤ 12 := by
    by_contra! hh
    rcases k with _|k <;> try omega
    have hz : counts (k+1) = 0 := by
      unfold counts
      split <;> omega
    omega
  interval_cases k <;> simp only [counts] at hi
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 3, cellAt 1 i = asCell (row FrontierChunk000.bytes 1 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inl mem
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 14, cellAt 2 i = asCell (row FrontierChunk001.bytes 2 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inl mem)
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 93, cellAt 3 i = asCell (row FrontierChunk002.bytes 3 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inl mem))
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 835, cellAt 4 i = asCell (row FrontierChunk003.bytes 4 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inl mem)))
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 9121, cellAt 5 i = asCell (row FrontierChunk004.bytes 5 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 109660, cellAt 6 i = asCell (row FrontierChunk005.bytes 6 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))
  · have qbound : i / 400000 ≤ 3 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 400000, cellAt 7 i = asCell (row FrontierChunk006.bytes 7 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))
    · have mem : ∃ t : Fin 400000, cellAt 7 i = asCell (row FrontierChunk007.bytes 7 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))
    · have mem : ∃ t : Fin 400000, cellAt 7 i = asCell (row FrontierChunk008.bytes 7 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))
    · have mem : ∃ t : Fin 97444, cellAt 7 i = asCell (row FrontierChunk009.bytes 7 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))
  · have qbound : i / 400000 ≤ 34 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk010.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk011.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk012.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk013.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk014.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk015.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk016.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk017.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk018.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk019.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk020.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk021.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk022.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk023.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk024.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk025.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk026.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk027.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk028.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk029.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk030.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk031.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk032.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk033.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk034.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk035.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk036.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk037.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk038.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk039.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk040.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk041.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk042.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 400000, cellAt 8 i = asCell (row FrontierChunk043.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))))))))))))))))
    · have mem : ∃ t : Fin 373757, cellAt 8 i = asCell (row FrontierChunk044.bytes 8 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))))))))))))))))
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 109166, cellAt 9 i = asCell (row FrontierChunk045.bytes 9 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))))))))))))))))))
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 790, cellAt 10 i = asCell (row FrontierChunk046.bytes 10 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))))))))))))))))))
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 74, cellAt 11 i = asCell (row FrontierChunk047.bytes 11 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem)))))))))))))))))))))))))))))))))))))))))))))))
  · have qbound : i / 400000 ≤ 0 := by omega
    interval_cases q : i / 400000
    · have mem : ∃ t : Fin 14, cellAt 12 i = asCell (row FrontierChunk048.bytes 12 t) := by
        refine ⟨⟨i % 400000, by omega⟩, ?_⟩
        simp only [cellAt,rowAt,rowBytes,q]
        rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mem))))))))))))))))))))))))))))))))))))))))))))))))

theorem no_support_at {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {k i : Nat} (hk : 0 < k) (hi : i < counts k) : ¬supports (cellAt k i) R :=
  no_design_on_archived_frontiers (archived_at hk hi)

/-- The numerical assertion is evaluated on the existing FrontierChunk.byte
constants, through the public row accessor used in all downstream checks. -/
def allShapes : Bool :=
  every (fun k => every (fun i => checkShape 0 (rowAt k i)) (counts k)) 13

set_option maxRecDepth 100000 in
theorem checked_shapes : allShapes = true := by native_decide

theorem valid_level {k i : Nat} (hi : i < counts k) : k < 13 := by
  by_contra! hh
  have hz : counts k = 0 := by unfold counts; split <;> omega
  omega

theorem row_shape {k i : Nat} (hi : i < counts k) :
    (∀ d ∈ rowAt k i, 0 ≤ d ∧ d < 119) ∧ (rowAt k i).Pairwise (· < ·) :=
  checkShape_sound _ _ (every_sound (every_sound checked_shapes k (valid_level hi)) i hi)

theorem row_sorted {k i : Nat} (hi : i < counts k) : (rowAt k i).Pairwise (· < ·) :=
  (row_shape hi).2

theorem row_bounded {k i d : Nat} (hi : i < counts k) (hd : d ∈ rowAt k i) : d < 119 :=
  ((row_shape hi).1 d hd).2

theorem card_cellAt {k i : Nat} (hi : i < counts k) : (cellAt k i).card = k := by
  rw [cellAt,card_asCell _ (fun _ hd => row_bounded hi hd) ((row_sorted hi).imp (fun h => Nat.ne_of_lt h)),rowAt_length]

#print axioms archived_at
#print axioms no_support_at
#print axioms card_cellAt

end Overnight.AtlasRows
