# Positive extension slots

At parent size \(k\), let \(i\) identify a row of the saved frontier and let \(d\) be an added partition. The positive-slot theorem quantifies over every such query. At grade 254 it returns an index in the common archive of 3,929 critical cells. At all other positive grades it returns an index in the saved frontier of size \(k+1\), and proves that the grade matches that child's recorded one-based death wave or the survivor code 255. In either case the certificate maps the *stored child* to the *parent with \(d\) inserted*. The map uses the eight-marking relabelling table compiled from the markings’ permutations.

The logical statement is in `PositiveSlots.lean`. `PositiveSlotCore.lean` proves that the two-word bit mask of a transported candidate represents exactly its partition labels. `PositiveSlotCheck.lean` lifts a successful row scan to an arbitrary positive slot. `PositiveFastSound.lean` proves equality of the forward checker and its compiled scanning routine. `PositiveSemantics.lean` assembles these statements with the actual frontier rows and grade tables. `PositiveChecked.lean` reflects the finite computation. It uses Lean 4.19's native evaluator.

The 13 sparse parent tables contain 136,532,558 records. The largest table, for size-seven parents, contains 123,292,117. The encoder packs a child ordinal and a marking-permutation ordinal into six printable base-93 digits. Row offsets use four digits. The 130 pages preserve row order, and each row takes its list of positive partition labels from the separate grade table. The checker tests the transported cell against each of those labels individually. The zero grade makes no positive assertion.

From the configured Lean 4.19 and Mathlib environment, first run the atlas witness exporter, the frontier and critical-certificate builds, the shared frontier lookup and the grade build. Supply their import directories and the exported `.off`, `.idx`, `.perm`, and `.d` files for parent sizes 000 through 012. From this directory run

```sh
bash rebuild_positive.sh "$MATHLIB_PROJECT" "$RAW_SLOTS" "$BUILD" \
  "$FRONTIER_LOOKUP_LIB" "$GRADE_LIB" "$ENUM_LIB" "$CONE_LIB" "$CRITICAL_LIB"
cmp positive-manifest.json "$BUILD/positive-manifest.json"
```

The input and literal counts and SHA-256 digests are in `positive-manifest.json`. The finite proof uses source-generated Lean shared libraries built with exported symbols and loaded through Lean's plugin interface. `PositiveControls.lean` also tests an incorrect marking permutation, an incorrect wave and an out-of-range critical index on the seed. The reproduction uses Bash, Python, NumPy, `lean`, `lake` and `leanc`.

The complete audit passed in 2 minutes 6 seconds wall time for the finite scan in this build. The compiler reported `propext`, `Lean.ofReduceBool`, and `Quot.sound` for the literal replay and additionally `Classical.choice` for the universal semantic theorem. The outputs are in `positive-all.log` and `positive-controls.log`.
