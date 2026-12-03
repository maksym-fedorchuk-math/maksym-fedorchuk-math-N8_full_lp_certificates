# Integral separators on the original strong-deadend records

Job 3608536 stored a nonzero integer alternative for 14,009,192 dead parents across sizes 6 through 12. This package formalizes the meaning of such a record in the same ordered-field enumeration model as the frontier analysis.

A job witness has 20 signed integer coefficients. The score of a label uses the 20 differences of pair incidences relative to the final pair at the distinguished marking 7. Appending the negative of the sum gives a 21-vector of sum zero. The adopted sign convention requires nonnegative scores on all labels of the parent and the auxiliary mask, and a strictly positive score on at least one parent label. A class with nonnegative coordinates entirely in that union and positive on each parent label would pair strictly positively with this zero pair relation.

`DeadSemantics.lean` proves that checking the sign bits and the parent/mask predicates suffices for `N8Audit.sepOn`. The sign table is a proposed certificate. Its negative and positive bits are individually verified for every one of the 119 divisor coordinates against the original integers and the incidence equations. For every parent, its own list of labels and its original 119-bit extra mask are checked against its designated vector. `DeadArchive.contains k r` indexes precisely the literal records in the generated `CertifiedDeadends.lean`. Each entry exposes its original source row, original positive one-based wave, parent cell, extra mask and zero-based dictionary entry. The seven nonempty parent sizes have 12, 343, 13,900,790, 107,481, 547, 5 and 14 records respectively. The dictionary contains 688,307 distinct original vectors.

`DeadBinding.lean` relates the compact collection of rejection records to the separate original-indexed wave table and published frontier using a row equality, equality of all 119 extra-mask coordinates, and agreement on the stage, source index and death wave. `original_dead_record` supplies this correspondence for **each original frontier parent with positive death wave**. `Overnight.AtlasRows.separatorAt` consequently returns an anchored separator for that parent and its exact original extra mask. `PackedMask.lean` proves the conversion from the 20 six-bit digits in the original-indexed mask table to those 119 coordinate tests. `DeadArchiveOrbit.lean` transports any stored separator to a relabelled parent. `DeadConsequences.lean` then excludes all real designs with support exactly equal to a recorded dead parent, and all designs positive throughout that parent whose other positive coordinates lie in its recorded mask.

`AnchorExample.lean` checks the distinction between exact and smaller support on eight specific labels. The seven partitions with two-point side {i, 7} carry a unit-weight design. Adjoining the partition with two-point side {0, 1} gives a parent for which an integer pair relation is nonnegative on the entire parent, strictly positive on the adjoined label and zero on the other seven.

## Reproduction

Use the complete extracted output of job 3608536, Python 3 with NumPy, a C++17 compiler with `__int128`, Lean 4.19.0 and the Mathlib revision given in the enumeration package. To regenerate indexed rows from the original SQLite records and confirm the dictionary, run

```sh
python3 check_support.py "$RUN" --dump-state "$WAVES"
python3 prepare_lean.py "$RUN" "$WAVES" "$DICTIONARY"
```

These commands check identifiers, exact parent ordering, original wave, original mask and all 20 integer coordinates. The reflected proof uses the immutable chunk digests in `dead-chunks.json` and `bindings.json`. Full literal chunks and compiled objects are generated into a disposable directory. For the core numeric and semantic checks run

```sh
python3 build.py "$RUN" "$WAVES" "$DICTIONARY" "$BUILD" "$MATHLIB_PROJECT" \
    "$FRONTIER_OLEAN_DIRECTORY" --workers 2
```

Add `--relabelling-oleans "$RELABELLING_OLEAN_DIRECTORY"` to this command to build the relabelled-record theorem as well.

After the index, original mask and frontier lookup modules are built, run

```sh
python3 bind_sources.py "$WAVES" "$BUILD" "$MATHLIB_PROJECT" \
    "$FRONTIER_OLEAN_DIRECTORY" "$SLOT_GRADES_OLEAN_DIRECTORY" \
    "$FRONTIER_LOOKUP_OLEAN_DIRECTORY" --workers 2
```

The `--workers` option controls the number of simultaneous Lean processes. Source and proof files live under `$BUILD/chunks` and `$BUILD/binding`; compiled objects are under `$BUILD/lib`. The generator preserves original record order within each parent size, using a compact pointer only to locate the source row's witness. The soundness proof checks the pointer, cell, mask and wave in Lean. The fast scans compile directly from Lean source; `DeadRecordSound.lean`, `DeadBatchSound.lean` and `DeadRawSound.lean` prove their agreement with the semantic predicates. The concrete data proofs use `native_decide` and Lean's native evaluation axiom `Lean.ofReduceBool`. Coverage of still-eligible extensions by an extra mask is checked separately by the orbit and wave computations.

The full clean numerical build is recorded in `clean-replay.log` and the final original-indexed build in `clean-binding.log`. The full axiom output is printed at the ends of those transcripts. `complete-link.log` records the first successful aggregate link.
