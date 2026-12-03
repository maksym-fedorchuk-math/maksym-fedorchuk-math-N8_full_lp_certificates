import FrontierLookup
namespace Overnight.AtlasRows
open N8Audit

theorem indexed_iff_archived (C : Finset Label) :
    (∃ k i, 0 < k ∧ i < counts k ∧ cellAt k i = C) ↔ inArchivedFrontier C := by
  constructor
  · rintro ⟨k,i,hk,hi,rfl⟩
    exact archived_at hk hi
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨1,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 3
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨2,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 14
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨3,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 93
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨4,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 835
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨5,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 9121
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨6,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 109660
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨7,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 1297444
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨7,(400000+i.val),by decide,?_,?_⟩
      · change (400000+i.val) < 1297444
        omega
      · have q : (400000+i.val)/400000 = 1 := by omega
        have m : (400000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨7,(800000+i.val),by decide,?_,?_⟩
      · change (800000+i.val) < 1297444
        omega
      · have q : (800000+i.val)/400000 = 2 := by omega
        have m : (800000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨7,(1200000+i.val),by decide,?_,?_⟩
      · change (1200000+i.val) < 1297444
        omega
      · have q : (1200000+i.val)/400000 = 3 := by omega
        have m : (1200000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 13973757
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(400000+i.val),by decide,?_,?_⟩
      · change (400000+i.val) < 13973757
        omega
      · have q : (400000+i.val)/400000 = 1 := by omega
        have m : (400000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(800000+i.val),by decide,?_,?_⟩
      · change (800000+i.val) < 13973757
        omega
      · have q : (800000+i.val)/400000 = 2 := by omega
        have m : (800000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(1200000+i.val),by decide,?_,?_⟩
      · change (1200000+i.val) < 13973757
        omega
      · have q : (1200000+i.val)/400000 = 3 := by omega
        have m : (1200000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(1600000+i.val),by decide,?_,?_⟩
      · change (1600000+i.val) < 13973757
        omega
      · have q : (1600000+i.val)/400000 = 4 := by omega
        have m : (1600000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(2000000+i.val),by decide,?_,?_⟩
      · change (2000000+i.val) < 13973757
        omega
      · have q : (2000000+i.val)/400000 = 5 := by omega
        have m : (2000000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(2400000+i.val),by decide,?_,?_⟩
      · change (2400000+i.val) < 13973757
        omega
      · have q : (2400000+i.val)/400000 = 6 := by omega
        have m : (2400000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(2800000+i.val),by decide,?_,?_⟩
      · change (2800000+i.val) < 13973757
        omega
      · have q : (2800000+i.val)/400000 = 7 := by omega
        have m : (2800000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(3200000+i.val),by decide,?_,?_⟩
      · change (3200000+i.val) < 13973757
        omega
      · have q : (3200000+i.val)/400000 = 8 := by omega
        have m : (3200000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(3600000+i.val),by decide,?_,?_⟩
      · change (3600000+i.val) < 13973757
        omega
      · have q : (3600000+i.val)/400000 = 9 := by omega
        have m : (3600000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(4000000+i.val),by decide,?_,?_⟩
      · change (4000000+i.val) < 13973757
        omega
      · have q : (4000000+i.val)/400000 = 10 := by omega
        have m : (4000000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(4400000+i.val),by decide,?_,?_⟩
      · change (4400000+i.val) < 13973757
        omega
      · have q : (4400000+i.val)/400000 = 11 := by omega
        have m : (4400000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(4800000+i.val),by decide,?_,?_⟩
      · change (4800000+i.val) < 13973757
        omega
      · have q : (4800000+i.val)/400000 = 12 := by omega
        have m : (4800000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(5200000+i.val),by decide,?_,?_⟩
      · change (5200000+i.val) < 13973757
        omega
      · have q : (5200000+i.val)/400000 = 13 := by omega
        have m : (5200000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(5600000+i.val),by decide,?_,?_⟩
      · change (5600000+i.val) < 13973757
        omega
      · have q : (5600000+i.val)/400000 = 14 := by omega
        have m : (5600000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(6000000+i.val),by decide,?_,?_⟩
      · change (6000000+i.val) < 13973757
        omega
      · have q : (6000000+i.val)/400000 = 15 := by omega
        have m : (6000000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(6400000+i.val),by decide,?_,?_⟩
      · change (6400000+i.val) < 13973757
        omega
      · have q : (6400000+i.val)/400000 = 16 := by omega
        have m : (6400000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(6800000+i.val),by decide,?_,?_⟩
      · change (6800000+i.val) < 13973757
        omega
      · have q : (6800000+i.val)/400000 = 17 := by omega
        have m : (6800000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(7200000+i.val),by decide,?_,?_⟩
      · change (7200000+i.val) < 13973757
        omega
      · have q : (7200000+i.val)/400000 = 18 := by omega
        have m : (7200000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(7600000+i.val),by decide,?_,?_⟩
      · change (7600000+i.val) < 13973757
        omega
      · have q : (7600000+i.val)/400000 = 19 := by omega
        have m : (7600000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(8000000+i.val),by decide,?_,?_⟩
      · change (8000000+i.val) < 13973757
        omega
      · have q : (8000000+i.val)/400000 = 20 := by omega
        have m : (8000000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(8400000+i.val),by decide,?_,?_⟩
      · change (8400000+i.val) < 13973757
        omega
      · have q : (8400000+i.val)/400000 = 21 := by omega
        have m : (8400000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(8800000+i.val),by decide,?_,?_⟩
      · change (8800000+i.val) < 13973757
        omega
      · have q : (8800000+i.val)/400000 = 22 := by omega
        have m : (8800000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(9200000+i.val),by decide,?_,?_⟩
      · change (9200000+i.val) < 13973757
        omega
      · have q : (9200000+i.val)/400000 = 23 := by omega
        have m : (9200000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(9600000+i.val),by decide,?_,?_⟩
      · change (9600000+i.val) < 13973757
        omega
      · have q : (9600000+i.val)/400000 = 24 := by omega
        have m : (9600000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(10000000+i.val),by decide,?_,?_⟩
      · change (10000000+i.val) < 13973757
        omega
      · have q : (10000000+i.val)/400000 = 25 := by omega
        have m : (10000000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(10400000+i.val),by decide,?_,?_⟩
      · change (10400000+i.val) < 13973757
        omega
      · have q : (10400000+i.val)/400000 = 26 := by omega
        have m : (10400000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(10800000+i.val),by decide,?_,?_⟩
      · change (10800000+i.val) < 13973757
        omega
      · have q : (10800000+i.val)/400000 = 27 := by omega
        have m : (10800000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(11200000+i.val),by decide,?_,?_⟩
      · change (11200000+i.val) < 13973757
        omega
      · have q : (11200000+i.val)/400000 = 28 := by omega
        have m : (11200000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(11600000+i.val),by decide,?_,?_⟩
      · change (11600000+i.val) < 13973757
        omega
      · have q : (11600000+i.val)/400000 = 29 := by omega
        have m : (11600000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(12000000+i.val),by decide,?_,?_⟩
      · change (12000000+i.val) < 13973757
        omega
      · have q : (12000000+i.val)/400000 = 30 := by omega
        have m : (12000000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(12400000+i.val),by decide,?_,?_⟩
      · change (12400000+i.val) < 13973757
        omega
      · have q : (12400000+i.val)/400000 = 31 := by omega
        have m : (12400000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(12800000+i.val),by decide,?_,?_⟩
      · change (12800000+i.val) < 13973757
        omega
      · have q : (12800000+i.val)/400000 = 32 := by omega
        have m : (12800000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(13200000+i.val),by decide,?_,?_⟩
      · change (13200000+i.val) < 13973757
        omega
      · have q : (13200000+i.val)/400000 = 33 := by omega
        have m : (13200000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨8,(13600000+i.val),by decide,?_,?_⟩
      · change (13600000+i.val) < 13973757
        omega
      · have q : (13600000+i.val)/400000 = 34 := by omega
        have m : (13600000+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨9,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 109166
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨10,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 790
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨11,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 74
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      refine ⟨12,(0+i.val),by decide,?_,?_⟩
      · change (0+i.val) < 14
        omega
      · have q : (0+i.val)/400000 = 0 := by omega
        have m : (0+i.val)%400000 = i.val := by omega
        simp only [cellAt,rowAt,rowBytes,q,m]
        rfl
    · obtain ⟨i,rfl⟩ := h
      have hi := i.isLt
      omega
#print axioms indexed_iff_archived
end Overnight.AtlasRows
