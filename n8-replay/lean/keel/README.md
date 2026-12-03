# Section 6.1 and rational feasibility

Use Lean 4.19.0 with Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Set `MATHLIB_PROJECT` to the path of the pinned Lake project and put `lean` and `lake` on the path. See the rebuild commands below. The general results are polymorphic in a linearly ordered field, so they apply to the real numbers.

## Pair balance, the quotient presentation, and the normalization

`KeelBalance.lean` models each partition as a Boolean assignment of marks to sides. The pair weight is computed in the part which omits the distinguished marking. The separation weight is the sum over partitions which put the marked pair on opposite sides. All sums and arbitrary weights are over the coefficient field.

* `twice_pair` equates twice the pair sum at t with d(t,i)+d(t,j)−d(i,j), including signed weights.
* `balanced_iff_descends` identifies balanced boundary assignments with degree pairings on the quotient of all cotangent/boundary coefficient tuples by translates and multiples of the pair-separation relations. In the geometric application, Keel's presentation identifies this quotient with the numerical divisor space. `complete_degrees` gives the missing cotangent coordinates, `unique_cotangent` proves their uniqueness for at least three markings, and `reroot` proves the balance condition at every marking.
* `qFormula` proves the formula for ψ−δ by summing all ordered pair-separation identities. `properCoefficient` proves each coefficient is positive for a proper partition. `q_positive` proves strict positivity of that divisor on every nonzero, nonnegative design satisfying the Keel relations. `unit_on_four_parts` evaluates the same divisor as 1 by the three pair-union/four-branch F-curve intersection rule, with `qCoeff_singleton` justifying inclusion of singleton cuts at coefficient zero.
* `all_pair_coverage` proves that nonzero nonnegative weights on proper partitions cover every pair at every marking.

The moduli-space identification and the geometric formula for boundary/F-curve intersections are taken from the paper's Section 2 and the cited presentations.

## Real and rational cone membership

`RationalFeasibility.lean` gives a Fourier–Motzkin proof for finite rational weak affine inequalities. Eliminating a variable keeps zero-coefficient constraints and introduces a comparison for every positive/negative coefficient pair. After obtaining rational coordinates for the projected problem, the proof chooses a rational value between its finitely many lower and upper bounds. It treats empty bound sets explicitly.

`rational_point` constructs the rational witness at the level of existence in the kernel. `rational_conic_coefficients` specializes it to the paper’s real-to-rational effectivity implication. Given rational coordinates for a target divisor and a finite collection of rational boundary generators, any nonnegative real expansion implies a nonnegative rational expansion.

The statements are uniform in the finite number of variables, markings or inequalities. The audit transcripts list only the Lean foundations `propext`, `Classical.choice` and `Quot.sound`. Neither file uses `native_decide`.

## Rational equivalence and the eight-marking Strong F statement

`KeelMoves.lean` proves that three explicit half-multiples of the pair-separation relations replace the rooted cotangent generator by a rooted pair sum. Subtracting two such identities shows that each difference row and every finite rational linear combination of the rows preserves equality in the presented Picard group.

`PrimalEffectivity.lean` invokes the finite Farkas theorem in the cone directory to obtain an effective representative directly over the rational numbers. Its abstract result is `Overnight.Cone.boundary_representative_of_containment`. The specialization to the 119-by-1701 matrix supplies rational multipliers for the actual 168 rooted pair equations, some redundant.

`N8Picard.lean` identifies those difference rows with the actual pairs in the submitted computation. It eliminates all singleton cotangent coefficients in the presentation and checks the cotangent and proper-boundary evaluations on the four-partition curves. Its final theorem `Overnight.N8Geometry.rational_strong_F` says that any F-nef class in the rational Keel presentation equals a nonnegative rational boundary combination in that same quotient. Its two finite-run hypotheses are the `Run` and `reps` arguments of `eight_marking_inclusion`. The geometric identification of the displayed rational Picard presentation with the moduli space and its F-curve intersection formulas are imported mathematical results.

## Rebuild

The portable shell entry point has two modes. With only `MATHLIB_PROJECT` set, `bash check.sh` checks KeelBalance, KeelMoves and RationalFeasibility. To also check both eight-marking files on the literal archived data, run the following from the directory containing this README. Use absolute paths for the three directories. The `RUN` directory contains the archived frontiers.

```sh
export MATHLIB_PROJECT=/absolute/path/to/configured/pinned/mathlib/project
RUN=/absolute/path/to/unpacked/run
WORK=/absolute/path/to/disposable/build
python ../enumeration/build_all.py "$RUN" "$WORK/frontiers" --mathlib-project "$MATHLIB_PROJECT" --workers 2
bash ../cone/rebuild.sh "$MATHLIB_PROJECT" "$WORK/frontiers/lib" "$WORK/cone"
ENUM_OLEANS="$WORK/frontiers/lib" CONE_OLEANS="$WORK/cone" BUILD_DIR="$WORK/keel" bash check.sh
```

`full-build.log` records this final five-module checker run. The finite data checks in the eight-marking conclusion use Lean 4.19.0's native evaluator and add `Lean.ofReduceBool` to the core axioms in the transcript. The three field-theoretic modules do not use it.

## Effective Boundary Lemma

`EffectiveBoundary.lean` proves Lemma 5.4 on page 10 in the cotangent-and-boundary presentation over the rationals. Its theorem `class_eq_iff_cut_weights` says that two coefficient lists represent the same class precisely when their signed difference is the cut flow of a rational weighting of the complete graph. The proof sums elementary pair-separation relations in one direction and recovers a single weighting from an arbitrary chain of quotient identifications in the other. Singleton boundary generators represent minus the cotangent classes.

`effective_iff_cut_bounds` then characterizes the existence of a nonnegative representative using proper boundary divisors by a graph weight whose proper cuts meet each prescribed lower bound and whose singleton cuts attain equality. `BoundaryCuts.lean` proves the ordered-side double-sum formula and `rooted_effective_iff_graph_mass`, the version used in the ascent argument. It indexes each proper partition exactly once by its side omitting a chosen marking. No external effectiveness theorem is assumed. The identification of the general presentation with the geometric Picard group remains the cited geometric input. These proofs use ordinary Lean kernel reasoning and no native decision procedures. The two modules are included in `check.sh`.
