import CertifiedDeadends
import EmptyDeathStages
import BindingChunk000
import BindingChunk001
import BindingChunk002
import BindingChunk003
import BindingChunk004
import BindingChunk005
import BindingChunk006
import BindingChunk007
import BindingChunk008
import BindingChunk009
import BindingChunk010
import BindingChunk011
import BindingChunk012
import BindingChunk013
import BindingChunk014
import BindingChunk015
import BindingChunk016
import BindingChunk017
import BindingChunk018
import BindingChunk019
import BindingChunk020
import BindingChunk021
import BindingChunk022
import BindingChunk023
import BindingChunk024
import BindingChunk025
import BindingChunk026
import BindingChunk027
import BindingChunk028
import BindingChunk029
import BindingChunk030
import BindingChunk031
import BindingChunk032
import BindingChunk033
import BindingChunk034
import BindingChunk035
import BindingChunk036
import BindingChunk037
import BindingChunk038
import BindingChunk039
import BindingChunk040

set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Overnight.AtlasRows
open N8Audit N8Audit.DeadArchive
private theorem linked_0 {i : Nat} (hlo : 0≤i) (hhi : i<109660) (hd : 0<deathAt 6 i) :
    ∃ r, contains 6 r ∧ bound 6 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk000.checked hlo hhi hd
  refine ⟨entry DeadChunk000.bytes 6 j.val,?_,hj⟩
  have hit : 6 = 6 ∧ ∃ t : Fin 12, entry DeadChunk000.bytes 6 j.val = entry DeadChunk000.bytes 6 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inl hit
private theorem linked_1 {i : Nat} (hlo : 0≤i) (hhi : i<1297444) (hd : 0<deathAt 7 i) :
    ∃ r, contains 7 r ∧ bound 7 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk001.checked hlo hhi hd
  refine ⟨entry DeadChunk001.bytes 7 j.val,?_,hj⟩
  have hit : 7 = 7 ∧ ∃ t : Fin 343, entry DeadChunk001.bytes 7 j.val = entry DeadChunk001.bytes 7 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inl hit)
private theorem linked_2 {i : Nat} (hlo : 0≤i) (hhi : i<402732) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk002.checked hlo hhi hd
  refine ⟨entry DeadChunk002.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk002.bytes 8 j.val = entry DeadChunk002.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inl hit))
private theorem linked_3 {i : Nat} (hlo : 402732≤i) (hhi : i<802753) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk003.checked hlo hhi hd
  refine ⟨entry DeadChunk003.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk003.bytes 8 j.val = entry DeadChunk003.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inl hit)))
private theorem linked_4 {i : Nat} (hlo : 802753≤i) (hhi : i<1202853) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk004.checked hlo hhi hd
  refine ⟨entry DeadChunk004.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk004.bytes 8 j.val = entry DeadChunk004.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))
private theorem linked_5 {i : Nat} (hlo : 1202853≤i) (hhi : i<1602924) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk005.checked hlo hhi hd
  refine ⟨entry DeadChunk005.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk005.bytes 8 j.val = entry DeadChunk005.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))
private theorem linked_6 {i : Nat} (hlo : 1602924≤i) (hhi : i<2003121) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk006.checked hlo hhi hd
  refine ⟨entry DeadChunk006.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk006.bytes 8 j.val = entry DeadChunk006.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))
private theorem linked_7 {i : Nat} (hlo : 2003121≤i) (hhi : i<2403419) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk007.checked hlo hhi hd
  refine ⟨entry DeadChunk007.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk007.bytes 8 j.val = entry DeadChunk007.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))
private theorem linked_8 {i : Nat} (hlo : 2403419≤i) (hhi : i<2804552) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk008.checked hlo hhi hd
  refine ⟨entry DeadChunk008.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk008.bytes 8 j.val = entry DeadChunk008.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))
private theorem linked_9 {i : Nat} (hlo : 2804552≤i) (hhi : i<3204973) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk009.checked hlo hhi hd
  refine ⟨entry DeadChunk009.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk009.bytes 8 j.val = entry DeadChunk009.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))
private theorem linked_10 {i : Nat} (hlo : 3204973≤i) (hhi : i<3605284) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk010.checked hlo hhi hd
  refine ⟨entry DeadChunk010.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk010.bytes 8 j.val = entry DeadChunk010.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))
private theorem linked_11 {i : Nat} (hlo : 3605284≤i) (hhi : i<4005955) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk011.checked hlo hhi hd
  refine ⟨entry DeadChunk011.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk011.bytes 8 j.val = entry DeadChunk011.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))
private theorem linked_12 {i : Nat} (hlo : 4005955≤i) (hhi : i<4406308) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk012.checked hlo hhi hd
  refine ⟨entry DeadChunk012.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk012.bytes 8 j.val = entry DeadChunk012.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))
private theorem linked_13 {i : Nat} (hlo : 4406308≤i) (hhi : i<4807114) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk013.checked hlo hhi hd
  refine ⟨entry DeadChunk013.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk013.bytes 8 j.val = entry DeadChunk013.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))
private theorem linked_14 {i : Nat} (hlo : 4807114≤i) (hhi : i<5207581) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk014.checked hlo hhi hd
  refine ⟨entry DeadChunk014.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk014.bytes 8 j.val = entry DeadChunk014.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))
private theorem linked_15 {i : Nat} (hlo : 5207581≤i) (hhi : i<5607786) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk015.checked hlo hhi hd
  refine ⟨entry DeadChunk015.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk015.bytes 8 j.val = entry DeadChunk015.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))
private theorem linked_16 {i : Nat} (hlo : 5607786≤i) (hhi : i<6007967) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk016.checked hlo hhi hd
  refine ⟨entry DeadChunk016.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk016.bytes 8 j.val = entry DeadChunk016.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))
private theorem linked_17 {i : Nat} (hlo : 6007967≤i) (hhi : i<6408781) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk017.checked hlo hhi hd
  refine ⟨entry DeadChunk017.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk017.bytes 8 j.val = entry DeadChunk017.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))
private theorem linked_18 {i : Nat} (hlo : 6408781≤i) (hhi : i<6809539) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk018.checked hlo hhi hd
  refine ⟨entry DeadChunk018.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk018.bytes 8 j.val = entry DeadChunk018.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))
private theorem linked_19 {i : Nat} (hlo : 6809539≤i) (hhi : i<7210130) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk019.checked hlo hhi hd
  refine ⟨entry DeadChunk019.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk019.bytes 8 j.val = entry DeadChunk019.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))
private theorem linked_20 {i : Nat} (hlo : 7210130≤i) (hhi : i<7611319) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk020.checked hlo hhi hd
  refine ⟨entry DeadChunk020.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk020.bytes 8 j.val = entry DeadChunk020.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))
private theorem linked_21 {i : Nat} (hlo : 7611319≤i) (hhi : i<8012314) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk021.checked hlo hhi hd
  refine ⟨entry DeadChunk021.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk021.bytes 8 j.val = entry DeadChunk021.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))
private theorem linked_22 {i : Nat} (hlo : 8012314≤i) (hhi : i<8413352) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk022.checked hlo hhi hd
  refine ⟨entry DeadChunk022.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk022.bytes 8 j.val = entry DeadChunk022.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))))
private theorem linked_23 {i : Nat} (hlo : 8413352≤i) (hhi : i<8814764) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk023.checked hlo hhi hd
  refine ⟨entry DeadChunk023.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk023.bytes 8 j.val = entry DeadChunk023.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))))
private theorem linked_24 {i : Nat} (hlo : 8814764≤i) (hhi : i<9216656) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk024.checked hlo hhi hd
  refine ⟨entry DeadChunk024.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk024.bytes 8 j.val = entry DeadChunk024.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))))))
private theorem linked_25 {i : Nat} (hlo : 9216656≤i) (hhi : i<9617609) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk025.checked hlo hhi hd
  refine ⟨entry DeadChunk025.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk025.bytes 8 j.val = entry DeadChunk025.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))))))
private theorem linked_26 {i : Nat} (hlo : 9617609≤i) (hhi : i<10019519) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk026.checked hlo hhi hd
  refine ⟨entry DeadChunk026.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk026.bytes 8 j.val = entry DeadChunk026.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))))))))
private theorem linked_27 {i : Nat} (hlo : 10019519≤i) (hhi : i<10422030) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk027.checked hlo hhi hd
  refine ⟨entry DeadChunk027.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk027.bytes 8 j.val = entry DeadChunk027.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))))))))
private theorem linked_28 {i : Nat} (hlo : 10422030≤i) (hhi : i<10825003) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk028.checked hlo hhi hd
  refine ⟨entry DeadChunk028.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk028.bytes 8 j.val = entry DeadChunk028.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))))))))))
private theorem linked_29 {i : Nat} (hlo : 10825003≤i) (hhi : i<11228608) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk029.checked hlo hhi hd
  refine ⟨entry DeadChunk029.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk029.bytes 8 j.val = entry DeadChunk029.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))))))))))
private theorem linked_30 {i : Nat} (hlo : 11228608≤i) (hhi : i<11630685) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk030.checked hlo hhi hd
  refine ⟨entry DeadChunk030.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk030.bytes 8 j.val = entry DeadChunk030.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))))))))))))
private theorem linked_31 {i : Nat} (hlo : 11630685≤i) (hhi : i<12037976) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk031.checked hlo hhi hd
  refine ⟨entry DeadChunk031.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk031.bytes 8 j.val = entry DeadChunk031.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))))))))))))
private theorem linked_32 {i : Nat} (hlo : 12037976≤i) (hhi : i<12443859) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk032.checked hlo hhi hd
  refine ⟨entry DeadChunk032.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk032.bytes 8 j.val = entry DeadChunk032.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))))))))))))))
private theorem linked_33 {i : Nat} (hlo : 12443859≤i) (hhi : i<12848345) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk033.checked hlo hhi hd
  refine ⟨entry DeadChunk033.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk033.bytes 8 j.val = entry DeadChunk033.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))))))))))))))
private theorem linked_34 {i : Nat} (hlo : 12848345≤i) (hhi : i<13254023) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk034.checked hlo hhi hd
  refine ⟨entry DeadChunk034.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk034.bytes 8 j.val = entry DeadChunk034.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))))))))))))))))
private theorem linked_35 {i : Nat} (hlo : 13254023≤i) (hhi : i<13662387) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk035.checked hlo hhi hd
  refine ⟨entry DeadChunk035.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 400000, entry DeadChunk035.bytes 8 j.val = entry DeadChunk035.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))))))))))))))))
private theorem linked_36 {i : Nat} (hlo : 13662387≤i) (hhi : i<13973757) (hd : 0<deathAt 8 i) :
    ∃ r, contains 8 r ∧ bound 8 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk036.checked hlo hhi hd
  refine ⟨entry DeadChunk036.bytes 8 j.val,?_,hj⟩
  have hit : 8 = 8 ∧ ∃ t : Fin 300790, entry DeadChunk036.bytes 8 j.val = entry DeadChunk036.bytes 8 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))))))))))))))))))
private theorem linked_37 {i : Nat} (hlo : 0≤i) (hhi : i<109166) (hd : 0<deathAt 9 i) :
    ∃ r, contains 9 r ∧ bound 9 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk037.checked hlo hhi hd
  refine ⟨entry DeadChunk037.bytes 9 j.val,?_,hj⟩
  have hit : 9 = 9 ∧ ∃ t : Fin 107481, entry DeadChunk037.bytes 9 j.val = entry DeadChunk037.bytes 9 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))))))))))))))))))
private theorem linked_38 {i : Nat} (hlo : 0≤i) (hhi : i<790) (hd : 0<deathAt 10 i) :
    ∃ r, contains 10 r ∧ bound 10 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk038.checked hlo hhi hd
  refine ⟨entry DeadChunk038.bytes 10 j.val,?_,hj⟩
  have hit : 10 = 10 ∧ ∃ t : Fin 547, entry DeadChunk038.bytes 10 j.val = entry DeadChunk038.bytes 10 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))))))))))))))))))))))))))))))))))
private theorem linked_39 {i : Nat} (hlo : 0≤i) (hhi : i<74) (hd : 0<deathAt 11 i) :
    ∃ r, contains 11 r ∧ bound 11 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk039.checked hlo hhi hd
  refine ⟨entry DeadChunk039.bytes 11 j.val,?_,hj⟩
  have hit : 11 = 11 ∧ ∃ t : Fin 5, entry DeadChunk039.bytes 11 j.val = entry DeadChunk039.bytes 11 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))))))))))))))))))))))))))))))))))
private theorem linked_40 {i : Nat} (hlo : 0≤i) (hhi : i<14) (hd : 0<deathAt 12 i) :
    ∃ r, contains 12 r ∧ bound 12 i r = true := by
  obtain ⟨j,hj⟩ := source_bound BindingChunk040.checked hlo hhi hd
  refine ⟨entry DeadChunk040.bytes 12 j.val,?_,hj⟩
  have hit : 12 = 12 ∧ ∃ t : Fin 14, entry DeadChunk040.bytes 12 j.val = entry DeadChunk040.bytes 12 t.val :=
    ⟨rfl,j,rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hit))))))))))))))))))))))))))))))))))))))))

theorem original_dead_record {k i : Nat} (hk : k<13) (hi : i<counts k) (hd : 0<deathAt k i) :
    ∃ r, contains k r ∧ r.sourceIndex=i ∧ r.wave=deathAt k i ∧ parent r=cellAt k i ∧ extras r=extraAt k i := by
  suffices h : ∃ r, contains k r ∧ bound k i r = true by
    obtain ⟨r,hr,hb⟩ := h
    exact ⟨r,hr,bound_sound hb⟩
  interval_cases k
  · have q := (beq_iff_eq.mp (every_sound zero_0 i hi))
    omega
  · have q := (beq_iff_eq.mp (every_sound zero_1 i hi))
    omega
  · have q := (beq_iff_eq.mp (every_sound zero_2 i hi))
    omega
  · have q := (beq_iff_eq.mp (every_sound zero_3 i hi))
    omega
  · have q := (beq_iff_eq.mp (every_sound zero_4 i hi))
    omega
  · have q := (beq_iff_eq.mp (every_sound zero_5 i hi))
    omega
  · simp only [counts] at hi
    exact linked_0 (by omega) hi hd
  · simp only [counts] at hi
    exact linked_1 (by omega) hi hd
  · simp only [counts] at hi
    by_cases cutoff_0 : i < 402732
    · exact linked_2 (by omega) cutoff_0 hd
    by_cases cutoff_1 : i < 802753
    · exact linked_3 (by omega) cutoff_1 hd
    by_cases cutoff_2 : i < 1202853
    · exact linked_4 (by omega) cutoff_2 hd
    by_cases cutoff_3 : i < 1602924
    · exact linked_5 (by omega) cutoff_3 hd
    by_cases cutoff_4 : i < 2003121
    · exact linked_6 (by omega) cutoff_4 hd
    by_cases cutoff_5 : i < 2403419
    · exact linked_7 (by omega) cutoff_5 hd
    by_cases cutoff_6 : i < 2804552
    · exact linked_8 (by omega) cutoff_6 hd
    by_cases cutoff_7 : i < 3204973
    · exact linked_9 (by omega) cutoff_7 hd
    by_cases cutoff_8 : i < 3605284
    · exact linked_10 (by omega) cutoff_8 hd
    by_cases cutoff_9 : i < 4005955
    · exact linked_11 (by omega) cutoff_9 hd
    by_cases cutoff_10 : i < 4406308
    · exact linked_12 (by omega) cutoff_10 hd
    by_cases cutoff_11 : i < 4807114
    · exact linked_13 (by omega) cutoff_11 hd
    by_cases cutoff_12 : i < 5207581
    · exact linked_14 (by omega) cutoff_12 hd
    by_cases cutoff_13 : i < 5607786
    · exact linked_15 (by omega) cutoff_13 hd
    by_cases cutoff_14 : i < 6007967
    · exact linked_16 (by omega) cutoff_14 hd
    by_cases cutoff_15 : i < 6408781
    · exact linked_17 (by omega) cutoff_15 hd
    by_cases cutoff_16 : i < 6809539
    · exact linked_18 (by omega) cutoff_16 hd
    by_cases cutoff_17 : i < 7210130
    · exact linked_19 (by omega) cutoff_17 hd
    by_cases cutoff_18 : i < 7611319
    · exact linked_20 (by omega) cutoff_18 hd
    by_cases cutoff_19 : i < 8012314
    · exact linked_21 (by omega) cutoff_19 hd
    by_cases cutoff_20 : i < 8413352
    · exact linked_22 (by omega) cutoff_20 hd
    by_cases cutoff_21 : i < 8814764
    · exact linked_23 (by omega) cutoff_21 hd
    by_cases cutoff_22 : i < 9216656
    · exact linked_24 (by omega) cutoff_22 hd
    by_cases cutoff_23 : i < 9617609
    · exact linked_25 (by omega) cutoff_23 hd
    by_cases cutoff_24 : i < 10019519
    · exact linked_26 (by omega) cutoff_24 hd
    by_cases cutoff_25 : i < 10422030
    · exact linked_27 (by omega) cutoff_25 hd
    by_cases cutoff_26 : i < 10825003
    · exact linked_28 (by omega) cutoff_26 hd
    by_cases cutoff_27 : i < 11228608
    · exact linked_29 (by omega) cutoff_27 hd
    by_cases cutoff_28 : i < 11630685
    · exact linked_30 (by omega) cutoff_28 hd
    by_cases cutoff_29 : i < 12037976
    · exact linked_31 (by omega) cutoff_29 hd
    by_cases cutoff_30 : i < 12443859
    · exact linked_32 (by omega) cutoff_30 hd
    by_cases cutoff_31 : i < 12848345
    · exact linked_33 (by omega) cutoff_31 hd
    by_cases cutoff_32 : i < 13254023
    · exact linked_34 (by omega) cutoff_32 hd
    by_cases cutoff_33 : i < 13662387
    · exact linked_35 (by omega) cutoff_33 hd
    exact linked_36 (by omega) hi hd
  · simp only [counts] at hi
    exact linked_37 (by omega) hi hd
  · simp only [counts] at hi
    exact linked_38 (by omega) hi hd
  · simp only [counts] at hi
    exact linked_39 (by omega) hi hd
  · simp only [counts] at hi
    exact linked_40 (by omega) hi hd

/-- Every positive original death-time entry has its archived integer separator
on precisely its original recorded parent and mask. -/
theorem separatorAt {k i : Nat} (hk : k<13) (hi : i<counts k) (hd : 0<deathAt k i) :
    sepOn (cellAt k i) (cellAt k i ∪ extraAt k i) := by
  obtain ⟨r,hr,_,_,hc,he⟩ := original_dead_record hk hi hd
  rw [← hc,← he]
  exact every_record_separates hr

#print axioms original_dead_record
#print axioms separatorAt
end Overnight.AtlasRows
