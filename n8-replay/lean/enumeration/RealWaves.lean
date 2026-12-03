import CertifiedFrontiers
import Mathlib.Algebra.BigOperators.Fin

/-! Complete subdivision by sizes and simultaneous pruning waves for the real
(or any ordered field) pair-balanced design problem. Orbit expansion is encoded
by membership of *labelled* cells. A dead-parent rejection can be supplied as
an integer certificate nonnegative on all the available labels and positive on
at least one parent label. This theorem isolates the finite-orbit hypotheses. -/
namespace N8Audit
open scoped BigOperators

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def isCritical (P : (Label → R) → Prop) (C : Finset Label) : Prop :=
  ∃ v, P v ∧ v ≠ 0 ∧ ∀ d ∉ C, v d ≤ 0

omit [IsStrictOrderedRing R] in
theorem critical_mono {P : (Label → R) → Prop} {C S : Finset Label} (sub : C ⊆ S) :
    isCritical P C → isCritical P S := by
  rintro ⟨v,hp,hn,h⟩
  exact ⟨v,hp,hn,fun d hd => h d (fun hmem => hd (sub hmem))⟩

noncomputable def upper (active : Finset Label → Prop) (C : Finset Label) : Finset Label := by
  classical
  exact C ∪ Finset.univ.filter (fun d => d ∉ C ∧ active (insert d C))

/-- A zero-sum linear combination of pair equations with nonnegative scores on U
and at least one strictly positive score on C, in a common choice of root. -/
def sepOn (C U : Finset Label) : Prop :=
  ∃ (t : Mark) (z : PairAtMark → ℤ), ∑ p, z p = 0 ∧
    (∀ d ∈ U, 0 ≤ score z d.val t.val) ∧ ∃ d ∈ C, 0 < score z d.val t.val

/-- Conversion of the job's 20 pair-difference coordinates, which use the
*last* pair as reference, to zero-sum coefficients on the 21 pair sums. -/
def fromLastPair (z : Fin 20 → ℤ) : PairAtMark → ℤ :=
  Fin.lastCases (-(∑ j, z j)) z

theorem fromLastPair_zero (z : Fin 20 → ℤ) : (∑ p : PairAtMark, fromLastPair z p) = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [fromLastPair,Fin.lastCases_castSucc,Fin.lastCases_last,add_neg_cancel]

theorem fromLastPair_score (z : Fin 20 → ℤ) (d : Label) :
    score (fromLastPair z) d.val 7 =
      ∑ j : Fin 20, (N d.val 7 j.val - N d.val 7 20) * z j := by
  unfold score
  rw [Fin.sum_univ_castSucc]
  simp only [fromLastPair, Fin.lastCases_last, Fin.lastCases_castSucc,
    Fin.coe_castSucc, Fin.val_last, mul_neg]
  simp_rw [sub_mul,Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

/-- The row-score inequalities in the archived separator coordinate system
are exactly the strong-deadend conditions used by the reachability theorem. -/
theorem sepOn_of_job_coordinates {C U : Finset Label} (z : Fin 20 → ℤ)
    (nonneg : ∀ d ∈ U, 0 ≤ ∑ j : Fin 20, (N d.val 7 j.val - N d.val 7 20) * z j)
    (strict : ∃ d ∈ C, 0 < ∑ j : Fin 20, (N d.val 7 j.val - N d.val 7 20) * z j) :
    sepOn C U := by
  refine ⟨7,fromLastPair z,fromLastPair_zero z,?_,?_⟩
  · exact fun d hd => (fromLastPair_score z d).symm ▸ nonneg d hd
  · obtain ⟨d,hd,hs⟩ := strict
    exact ⟨d,hd,(fromLastPair_score z d).symm ▸ hs⟩

theorem anchor_separator_sound {C U : Finset Label} (hs : sepOn C U) {a : Label → R}
    (ha : effective a) (hC : C ⊆ support a) (hU : support a ⊆ U) : False := by
  obtain ⟨t,z,hz,hn,dpos,hd,hscore⟩ := hs
  have hsum : 0 < ∑ d, a d * (score z d.val t.val : R) := by
    apply Finset.sum_pos'
    · intro d _
      by_cases hd : d ∈ support a
      · exact mul_nonneg (ha.2.1 d) (Int.cast_nonneg.mpr (hn d (hU hd)))
      · have hzero : a d = 0 := le_antisymm (le_of_not_gt (hd ∘ support_iff.mpr)) (ha.2.1 d)
        simp [hzero]
    · exact ⟨dpos,Finset.mem_univ _,mul_pos (support_iff.mp (hC hd)) (Int.cast_pos.mpr hscore)⟩
  apply hsum.ne'
  have hz' : (∑ p, (z p : R)) = 0 := by rw [← Int.cast_sum, hz, Int.cast_zero]
  simp only [score,Int.cast_sum,Int.cast_mul,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ p : PairAtMark, mass a t p * (z p : R)) = 0
  simp_rw [ha.1 t]
  rw [← Finset.mul_sum, hz', mul_zero]

/-- A rejection and publication trace on actual labelled cells. The table is
closed under all marking relabelings before these predicates are interpreted. -/
structure Run (P : (Label → R) → Prop) where
  level : ℕ → Finset Label → Prop
  active : ℕ → ℕ → Finset Label → Prop
  dead : ℕ → ℕ → Finset Label → Prop
  waves : ℕ → ℕ
  seed : level 0 ∅
  /-- All-deletion coverage and soundness of the criticality dismissals. -/
  first : ∀ k < 13, ∀ T : Finset Label, T.card = k+1 →
    (∀ i ∈ T, level k (T.erase i)) → ¬ isCritical P T → active k 0 T
  /-- Any removed child has a dead parent, with the correct labelling. -/
  lost : ∀ k < 13, ∀ w < waves k, ∀ T : Finset Label, T.card = k+1 →
    active k w T → ¬active k (w+1) T → ∃ i ∈ T, dead k w (T.erase i)
  /-- The witness must cover the upper set at the *start* of this wave. -/
  sep : ∀ k < 13, ∀ w < waves k, ∀ C, dead k w C → sepOn C (upper (active k w) C)
  publish : ∀ k < 13, ∀ T, active k (waves k) T → level (k+1) T
  finished : ∀ T, ¬level 13 T

/-- For each design that is noncritical on its exact support, every one of its
subsets would survive at its own size. No minimality hypothesis is needed. -/
theorem reaches {P : (Label → R) → Prop} (run : Run P)
    {a : Label → R} (ha : effective a) (hn : ¬isCritical P (support a)) :
    ∀ k ≤ 13, ∀ C : Finset Label, C.card = k → C ⊆ support a → run.level k C := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ C hC _
    simpa [Finset.card_eq_zero.mp hC] using run.seed
  | succ k ih =>
    intro bound
    have hk : k < 13 := by omega
    have start : ∀ T : Finset Label, T.card = k+1 → T ⊆ support a → run.active k 0 T := by
      intro T hT sub
      apply run.first k hk T hT
      · intro i hi
        apply ih (by omega) (T.erase i)
        · rw [Finset.card_erase_of_mem hi,hT]; omega
        · exact fun _ hj => sub (Finset.mem_of_mem_erase hj)
      · exact fun hc => hn (critical_mono sub hc)
    have kept : ∀ w ≤ run.waves k, ∀ T : Finset Label,
        T.card = k+1 → T ⊆ support a → run.active k w T := by
      intro w
      induction w with
      | zero => exact fun _ => start
      | succ w prev =>
        intro bw T hT sub
        have hw : w < run.waves k := by omega
        have before := prev (by omega)
        by_contra gone
        obtain ⟨i,hi,dead⟩ := run.lost k hk w hw T hT (before T hT sub) gone
        have subparent : T.erase i ⊆ support a := fun _ hj => sub (Finset.mem_of_mem_erase hj)
        apply anchor_separator_sound (run.sep k hk w hw _ dead) ha subparent
        intro p hp
        by_cases hin : p ∈ T.erase i
        · exact Finset.mem_union_left _ hin
        · apply Finset.mem_union_right
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,hin,before _ ?_ (Finset.insert_subset hp subparent)⟩
          rw [Finset.card_insert_of_not_mem hin,Finset.card_erase_of_mem hi,hT]
          omega
    intro T hT sub
    exact run.publish k hk T (kept (run.waves k) le_rfl T hT sub)

/-- Design-preserving expansion (one direction suffices) from canonical
representatives to the labelled frontier used by the trace. -/
def represented (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (C : Finset Label) : Prop :=
  ∃ C₀ : Finset Label, inArchivedFrontier C₀ ∧ (supports C R → supports C₀ R)

/-- The Step-4 numerical hypothesis is discharged by the proof over the
embedded archived rows. Remaining hypotheses specify the orbit-expanded trace
and the association between its published levels and the archive. -/
theorem cells_critical_or_empty {P : (Label → R) → Prop} (run : Run P)
    (representatives : ∀ C : Finset Label, 0 < C.card → C.card < 13 →
      run.level C.card C → represented R C)
    {J : Finset Label} (existsDesign : supports J R) : isCritical P J := by
  obtain ⟨a,ha,hsub⟩ := existsDesign
  apply critical_mono hsub
  by_contra hn
  have reach := reaches run ha hn
  have small : (support a).card < 13 := by
    by_contra! big
    obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq big
    exact run.finished T (reach 13 le_rfl T card sub)
  obtain ⟨d,hd⟩ := ha.2.2
  have nonempty : 0 < (support a).card := Finset.card_pos.mpr ⟨d,support_iff.mpr hd⟩
  obtain ⟨C₀,arch,transport⟩ := representatives (support a) nonempty small
    (reach _ (Nat.le_of_lt small) _ rfl (fun _ h => h))
  exact no_design_on_archived_frontiers arch (transport ⟨a,ha,fun _ h => h⟩)

#print axioms sepOn_of_job_coordinates
#print axioms anchor_separator_sound
#print axioms reaches
#print axioms cells_critical_or_empty
end N8Audit
