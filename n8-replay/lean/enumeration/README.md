# The frontier design test and its relation to enumeration

## Concrete theorem

`N8Audit.no_design_on_archived_frontiers` quantifies over each of the actual 15,500,971 rows of the thirteen published frontiers of job 3608536, including the empty terminal frontier. For each row it excludes every nonzero nonnegative balanced design supported on any subset of its labels. The coefficient field is arbitrary with an ordered field structure and can be the real numbers. A balanced design has equal weighted pair sums at every distinguished marking; the connection with numerical curve classes is the separate geometric presentation in Section 6.1.

The row data are compiled into the Lean proposition. Each NumPy payload byte is shifted by one, leaving a single nonzero ASCII byte for each original partition ID. The files are split only on row boundaries to keep compiler memory bounded. Lean reads the literal bytes with `include_str` and its row accessor subtracts one. The Python preparer checks the thirteen SHA-256 hashes of the original NumPy files, validates the dimensions, byte layout and label ranges and regenerates these literals. `chunks.json` records each interval and digest. The link between the original serialization and the literals is this small, reproducible preparation and the input hashes. The Lean proof checks every embedded row, regardless of which certificates the preparer proposed.

`N8Audit.integral_separators_all_frontiers` gives a strict integer separating functional for every archived row. When a pair is missing at a marking, put weight –20 on that pair and 1 on the other 20. These numbers sum to zero. On every block in the cell the resulting score is positive. Only 2,426 rows cover every pair at every marking. For each of these `frontier-separators.json` supplies 21 zero-sum integer coefficients at root 7 in the code's zero-based notation. Lean checks positivity of their score on every partition in that row. The largest absolute coefficient in these supplemental certificates is 25. These certificates were constructed for this audit. The original job 3616550 reported the endpoint counts by size.

`FrontierSemantics.lean` proves the real-weight implications for missing pairs and integer separators. `ArchivedCells.lean` checks the semantic witness on each row, after an untrusted efficient choice of the witness. Finite computation uses Lean 4.19.0 `native_decide`, and its use of `Lean.ofReduceBool` is recorded in the axiom transcript. No solver or rank oracle is assumed. `CertifiedFrontiers.lean` gives the combined theorem over the 50 literal chunks. `FrontierSeparators.lean` gives the explicit universal positive-separator conclusion.

## Reachability

`N8Audit.reaches` in `RealWaves.lean` proves the first-removal induction for simultaneous waves on labelled cells with real weights. In this theorem the strict positivity on every parent label allows a separator that is positive on just one parent label. `N8Audit.cells_critical_or_empty` combines that induction with the concrete Step-4 theorem. Its run argument describes the single-deletion/criticality filter, wave incidences and their integer certificates, publication and the empty terminal level. Its other argument requests that every published nonempty cell be represented by a design-preserving relabeling of an archived row. The correctness of the concrete orbit and incidence reconstruction remains a separate part of the computational proof. This supplies a precise interface to that reconstruction.

## Reproduction

Use Lean 4.19.0, Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.10+ and NumPy. The `RUN` directory must contain `size-001/frontier.npy` through `size-013/frontier.npy`. The existing compressed data file `frontiers.tar.xz` from the N8 frontier kit can be unpacked to produce this layout.

With an installed, built Mathlib project, run the following from this directory. Set the paths to your local directories.

```sh
python build_all.py "$RUN" "$BUILD" --mathlib-project "$MATHLIB_PROJECT" --workers 2
```

Alternatively use the supplied Lake configuration here, run `lake update` and `lake build`, then supply this directory as `--mathlib-project`. The build directory contains the regenerated literal data, generated module sources and compiled Lean objects. Supply sufficient space for the generated files and use one worker if memory is limited. `build_all.py` fails on any failed proof. `all-frontiers.log` records the build for the submitted data. To independently regenerate the supplemental vectors, install SymPy and run

```sh
python prepare_separators.py "$RUN" regenerated.json
cmp regenerated.json frontier-separators.json
```

The generator uses exact linear algebra on a minor selected modulo two. Verification of the resulting integer scores is independent of that method.
