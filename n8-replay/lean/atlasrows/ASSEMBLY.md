# From the archive rows to the rational Picard class

The proof sources for the public declarations are in `CertifiedEight.lean`. `Overnight.CertifiedEight.cells` is the finite cell proposition. `Overnight.CertifiedEight.containment` works over any ordered field, including the real numbers. `Overnight.CertifiedEight.strong_F` states that a rational class in the Keel presentation that pairs nonnegatively with every four-partition F-curve has a representative with nonnegative rational coefficients on the 119 proper boundaries. The Picard presentation and its geometric interpretation are documented in the Keel audit.

`PositiveTrace.lean` proves the inference from a one-sided table of published extensions. Fix a putative noncritical effective design. For a parent inside its support and each remaining support label, a positive pointer gives one child and a marking permutation. To test whether a stored parent can die in wave $w$, transport the whole design through each deletion chart. The earlier-size induction gives a published sibling for each deleted label. By induction on $w$, each such sibling still exists at the start of the wave. The archived one-sided comparison therefore includes every label of the design in the parent's availability set. Its anchored separator contradicts that inclusion. The surviving parent then supplies an extension for every further label of the design. Following positive pointers reaches a saved design-free frontier of full support size or the empty level 13. Each relabelling transports the actual positive design. Duplicate representatives or duplicate positive pointers do not affect these implications.

`IndexAssembly.lean` instantiates the row indices as `Fin (counts k)`. Sorting and cardinality of actual boundary-label rows identify each abstract facet with its byte position. The parser interprets tag 254 as a verified critical dismissal, tag 255 as a published child that survives, and a positive ordinary tag as the child's death wave. The bit tests use the start of the wave, so a sibling assigned the same death wave is included. A published pointer's permutation is oriented from the archived child to the extension. The assembly inverts this relabelling to transport the design forward. `EntryMeaning.lean` interprets each critical pointer in the literal matrix using its nonnegative integral F-curve witness.

`JobEvidence.lean` fixes the child and marking-permutation ordinals to the literal packed positive-pointer database. Its special-purpose constructor consumes the finite pointer, deletion-chart and wave checks, together with an integer separator for each removed row.

For a clean build from the original cluster job, run `bash rebuild-eight.sh /path/to/original-run /path/to/mathlib-project /path/to/scratch` from the audit package directory. It validates the supplied run’s hashes and regenerates the critical witness file before compiling the certificate pipeline.

Recheck just the assembly after building the Keel, cone, enumeration, critical, relabelling, facet, publication, wave and anchored-separator modules. Include in the argument list every directory containing their compiled modules, including the generated data chunks.

```sh
./recheck_assembly.sh /path/to/mathlib-project /tmp/final-assembly \
  /path/to/cone-oleans /path/to/frontier-oleans /path/to/critical-oleans \
  /path/to/keel-oleans /path/to/relabel-oleans /path/to/row-oleans \
  /path/to/grade-oleans /path/to/facet-oleans /path/to/publication-oleans \
  /path/to/wave-oleans /path/to/deadend-oleans
```

The final transcript in `/tmp/final-assembly/assembly.log` prints the dependencies of all three theorems. Finite literal checks use Lean's native evaluator; the abstract row-induction theorem itself uses only the usual classical foundations.
