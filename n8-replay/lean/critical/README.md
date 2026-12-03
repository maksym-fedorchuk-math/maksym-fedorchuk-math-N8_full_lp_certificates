# Critical rows of job 3608536

The archived list contains 3,929 critical cells at sizes 3 through 13. For every member, `Overnight.CriticalArchive.all_archived_critical` proves criticality for the signed matrix of the 1,701 F-curves in `../cone/N8Geometry.lean`. It constructs the nonnegative F-curve coefficients from the archived positive integer multiplicities. The intersection vector is nonzero and its intersection with every proper boundary divisor outside the cell is nonpositive. The theorem applies to real coefficients and to any ordered field.

`all_archived_critical_run` expresses the same result in the labelled enumeration interface. In `CriticalOrbit.lean`, the predicate `containsArchivedCritical` requires that a marking permutation carry every label of an archived witness cell into the target cell. The theorems `critical_of_contains` and `run_critical_of_contains` transport the witness, including its F-coefficients, to that target. The relabelling proof uses the concrete signed matrix and its marking action.

## Inputs and reproduction

`critical-witnesses.json` contains the ordered list of four-partitions and the stage-by-stage original sparse witness records. With the extracted original run, Python 3 and NumPy, the following commands reconstruct the input. The replay checks each row of each `critical.npy` against its original JSONL witness, the concatenated `critical.dat`, the run modes and the geometry hashes.

```sh
python3 verify_critical.py "$RUN" --lean-data regenerated.json
cmp regenerated.json critical-witnesses.json
sha256sum critical-witnesses.json
```

The expected SHA-256 is `2d305c5404e78396b1ae12db859bb4be8a69827598b2972cf3978b277a86187c`. The output is in `input-replay.log`.

For Lean 4.19.0, build the enumeration, geometry and relabelling modules first. With Lean and Lake on PATH, invoke

```sh
./build.sh "$MATHLIB_PROJECT" "$FRONTIER_OLEAN_DIRECTORY" "$RELABELLING_OLEAN_DIRECTORY"
```

The cone objects are read from `../cone`. Set `CONE_OLEAN_DIR` to override this path. Both new compiled objects are written into the frontier object directory. `critical.log` records the successful build and its axioms. Sparse–dense equality uses the standard library axioms. Checking the input list uses `native_decide` and thus Lean's native evaluation axiom `Lean.ofReduceBool`. The geometric theorem certifies all listed labels and their relabellings. Coverage of the orbit enumeration and its pruning waves is a separate claim.
