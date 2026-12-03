# Relabelling the concrete eight-marking LPs

Every permutation of the eight markings induces a permutation of the 119 unordered proper partitions. The cut of a partition determines its label uniquely. For each transposition Lean verifies the concrete cuts and all pair incidences, allowing the distinguished marking and reference pair to move. The weights of a design push forward along the resulting label permutation. Consequently a cell and any relabelling support a nonzero effective design simultaneously, including designs whose support is a proper subset of the cell.

The same marking transpositions permute the 1,701 four-part partitions indexing F-curves. Lean verifies the transported four-branch key and agreement of each matrix entry against the actual matrix used by the cone formalization. Pushing a nonnegative combination of F-curves along this permutation preserves its boundary intersections. Thus criticality is invariant in both directions.

## Connection with the numerical orbit replay

`AtlasActions.lean` imports the actual `OrbitHints.action` byte table. Each of its 40,320 row indices determines a permutation of the eight markings. Lean verifies every numeric partition ID against the transported cut. The `atlas_exhaustive` theorem shows that every permutation occurs, by proving completeness of the permutation generator for every injective list of markings. `atlas_actions_sound` discharges the concrete action premise of the positive-pointer trace. The theorem `raw_orbit_iff` identifies mathematical and raw-table orbits in both directions. The integer strong dead-end separating vectors transport along the same action by `raw_atlas_anchor`. `AtlasBijection.lean` gives the inverse numeric index of any marking permutation by its lexicographic Lehmer rank and proves that the table contains zero duplicate permutations. Theorems `raw_atlas_design_and_critical` and `represented_of_raw_atlas` identify exactly what a checked numerical transporter certifies for the real design, criticality and frontier predicates. `sendsAtlas` is stated using the actual unsigned bytes read by the orbit replay.

## Reproduction

Use Lean 4.19.0 on Linux and the Mathlib project pinned for the overnight audit. Build the sibling enumeration and cone modules first, retaining their object directories. Then run

```sh
bash rebuild.sh "$MATHLIB_PROJECT" "$ENUM_OLEAN_DIR" "$CONE_OLEAN_DIR" "$RELABEL_BUILD"
```

The recorded dependency hashes identify the native orbit checker, curve-order file and semantic definitions used in this run. From the parent `lean` directory they can be checked with `sha256sum -c relabelling/dependency-sha256.txt`.

All finite calculations are closed Lean propositions proved with `native_decide`. Axiom transcripts record the use of `Lean.ofReduceBool` for native reduction. The generic field-level transport lemmas use ordinary kernel reasoning. Archival representative membership is supplied by `RealWaves`; the orbit checker independently establishes which transporter attaches to each incidence in job 3608536.
