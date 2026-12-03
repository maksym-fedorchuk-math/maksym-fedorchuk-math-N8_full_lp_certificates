import Audit.Bridge

/-! Corollary 1.2. The objects for positive genus are distinct from the
genus-zero geometry. In the flag locus the first g of g+n genus-zero labels
are permuted. The bridge and the unpointed equivalence are separate inputs. -/
namespace Audit.GKM
open Bridge

def generalAt (g : Geometry) (n : ℕ) :=
  ∀ D : g.Div n, g.FNef D → g.Nef D

def symmetricAt (g : Geometry) (n : ℕ) :=
  ∀ D : g.Div n, g.Symmetric D → g.FNef D → g.Nef D

/-- Genus-zero divisor data and positive-genus divisors refer to the same
algebraically closed base field, whose characteristic is the parameter p. -/
structure Families (g : Geometry) (p : ℕ) where
  positiveDiv : ℕ → ℕ → Type
  fnef : {gen n : ℕ} → positiveDiv gen n → Prop
  nef : {gen n : ℕ} → positiveDiv gen n → Prop
  invariant : (gen n : ℕ) → g.Div (gen+n) → Prop
  unpointed_invariant (gen : ℕ) (D : g.Div (gen+0)) :
    invariant gen 0 D ↔ g.Symmetric D

def positiveAt {g p} (h : Families g p) (gen n : ℕ) :=
  ∀ D : h.positiveDiv gen n, h.fnef D → h.nef D

def invariantAt {g p} (h : Families g p) (gen n : ℕ) :=
  ∀ D : g.Div (gen+n), h.invariant gen n D → g.FNef D → g.Nef D

/-- (0.3) only needs its genus-zero-to-positive-genus implication for F1.
The low-arity field covers the stable cases where the flag would have fewer
than four marked points. The unpointed equivalence (0.7) is used at g ≥ 4. -/
structure BridgeInputs {g p} (h : Families g p) : Prop where
  small : p ≠ 2 → ∀ gen n, 0 < gen → 3 ≤ 2*gen+n → gen+n < 4 → positiveAt h gen n
  bridge03 : p ≠ 2 → ∀ gen n, 0 < gen → 3 ≤ 2*gen+n → 4 ≤ gen+n →
    invariantAt h gen n → positiveAt h gen n

structure Inputs {g p} (h : Families g p) extends BridgeInputs h : Prop where
  unpointed07 : p ≠ 2 → ∀ gen, 4 ≤ gen → (positiveAt h gen 0 ↔ invariantAt h gen 0)

def allStable {g p} (h : Families g p) :=
  (∀ n, 4 ≤ n → generalAt g n) ∧
  (∀ gen n, 0 < gen → 3 ≤ 2*gen+n → positiveAt h gen n)

def allUnpointed {g p} (h : Families g p) :=
  ∀ gen, 2 ≤ gen → positiveAt h gen 0

theorem unpointed_invariant_iff {g p} (h : Families g p) (gen : ℕ) :
    invariantAt h gen 0 ↔ symmetricAt g gen := by
  constructor
  · intro test D sy
    exact test D ((h.unpointed_invariant _ _).2 sy)
  · intro test D inv
    exact test D ((h.unpointed_invariant _ _).1 inv)

/-- Corollary 1.2, under GKM over the fixed algebraically closed field. The
three-point genus-zero space has no nonzero numerical divisor classes. -/
theorem corollary_1_2 {g p} (h : Families g p) (G : Inputs h) (char : p ≠ 2) :
    (allStable h ↔ ∀ n, 4 ≤ n → symmetricAt g n) ∧
    ((∀ n, 4 ≤ n → symmetricAt g n) ↔ allUnpointed h) := by
  have zero := symmetric_iff_general g
  have all : allStable h ↔ ∀ n, 4 ≤ n → symmetricAt g n := by
    constructor
    · intro z
      exact zero.1 z.1
    · intro sym
      have genzero := zero.2 sym
      refine ⟨genzero,?_⟩
      intro gen n hgen stable
      by_cases big : 4 ≤ gen+n
      · apply G.bridge03 char _ _ hgen stable big
        exact fun D _inv hf => genzero _ big D hf
      · exact G.small char _ _ hgen stable (by omega)
  refine ⟨all,?_,?_⟩
  · intro sym gen hgen
    exact (all.2 sym).2 _ _ (by omega) (by omega)
  · intro unpoint gen hgen
    exact (unpointed_invariant_iff h gen).1
      ((G.unpointed07 char gen hgen).1 (unpoint gen (by omega)))

/-- Positive-genus part of Corollary 1.5 given the genus-zero bound, with
the two small unpointed genera handled in the stable low-arity case. -/
theorem unpointed_through_44 {g p} (h : Families g p) (G : BridgeInputs h)
    (char : p ≠ 2) (sym : ∀ n, 4 ≤ n → n ≤ 44 → symmetricAt g n)
    (gen : ℕ) (hgen : 2 ≤ gen) (bound : gen ≤ 44) : positiveAt h gen 0 := by
  by_cases big : 4 ≤ gen
  · apply G.bridge03 char gen 0 (by omega) (by omega) big
    exact (unpointed_invariant_iff h gen).2 (sym gen big bound)
  · exact G.small char gen 0 (by omega) (by omega) (by omega)

#print axioms corollary_1_2
end Audit.GKM
