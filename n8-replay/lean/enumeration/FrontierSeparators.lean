import CertifiedFrontiers

/-! Every saved frontier cell admits a strict *integral* separating functional.
For a missing pair at a root take weights 1 on all other pairs and -20 on the
missing pair. Their sum is zero and their score on every block in the cell is
positive. An explicit verified integer vector is used on the other 2,426 rows.
These certificates are reconstructed from the frozen frontier data. -/
namespace N8Audit

def missingVector (p : PairAtMark) (q : PairAtMark) : ℤ :=
  if q = p then -20 else 1

theorem missingVector_geometry :
    (∀ p : PairAtMark, (∑ q : PairAtMark, missingVector p q) = 0) ∧
    (∀ (d : Label) (t : Mark) (p : PairAtMark), hits d.val t.val p.val = false →
      0 < score (missingVector p) d.val t.val) := by native_decide

def positiveSeparator (C : Finset Label) : Prop :=
  ∃ (t : Mark) (z : PairAtMark → ℤ), (∑ p, z p) = 0 ∧
    ∀ d ∈ C, 0 < score z d.val t.val

theorem accepted_has_separator (ds : List Nat) (r : Reason) (h : accepts ds r = true) :
    positiveSeparator (asCell ds) := by
  cases r with
  | unknown => simp [accepts] at h
  | missing t p =>
    refine ⟨t,missingVector p,missingVector_geometry.1 p,?_⟩
    intro d hd
    apply missingVector_geometry.2 d t p
    have hh := List.all_eq_true.mp h d.val (mem_asCell.mp hd)
    rw [← correctBit d t p]
    simpa using hh
  | positive z =>
    simp [accepts,validPositive,Bool.and_eq_true,List.all_eq_true] at h
    exact ⟨7,zfun z,h.1.2,fun d hd => h.2 d.val (mem_asCell.mp hd)⟩

theorem integral_separators_all_frontiers {C : Finset Label} (h : inArchivedFrontier C) :
    positiveSeparator C := by
  obtain ⟨ds,rfl,checked⟩ := archived_rows_checked h
  exact accepted_has_separator ds _ checked


/-- A seven-partition star and the two ten-partition balanced configurations
give genuine nonzero rational unit-weight designs; the scanner rejects all
three as negative certificates. These serve as geometry and polarity controls. -/
def positiveControls : List (List Nat) :=
  [[112,113,114,115,116,117,118], [8,14,16,45,49,53,75,112,113,114],
   [14,17,19,20,101,106,113,114,115,116]]

def unitWeight (ds : List Nat) (d : Label) : ℚ := if d.val ∈ ds then 1 else 0

theorem known_design_controls : positiveControls.all (fun ds =>
    decide (∀ (t : Mark) (p : PairAtMark), mass (unitWeight ds) t p =
      mass (unitWeight ds) t 0) &&
    decide (∀ d : Label, 0 ≤ unitWeight ds d) &&
    decide (∃ d : Label, 0 < unitWeight ds d) &&
    !archiveCheck ds) = true := by native_decide

#print axioms known_design_controls
#print axioms integral_separators_all_frontiers
end N8Audit
