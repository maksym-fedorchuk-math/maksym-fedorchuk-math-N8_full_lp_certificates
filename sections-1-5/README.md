# Conditional Lean certification of Sections 1–5

This project formalizes deductions in *Symmetric and non-symmetric F-conjectures are equivalent*. It proves the attaching-weight construction, the graph inequalities for ascent of effectivity, and the induction on strict partitions in Lean 4.19.0. The geometric theorems state their inputs about moduli spaces as explicit hypotheses. [Final theorem statements](PaperConclusion.lean)

| Paper result | What Lean checks | Source |
| --- | --- | --- |
| Section 2, F-curve pairings | For any finite set of markings with one marking excluded, the common kernel of the four-part pairings on normalized rational coefficient functions is exactly the span of the singleton and pair Keel relations. | [Kernel and quotient equality](Audit/FCurveSeparation.lean) |
| Theorems 1.1 and 4.2 | Constructs the positive attaching weights and a symmetric F-nef function whose attaching coefficients give the original class in the rational Keel quotient. Using the geometric pullback formulas, deduces the equivalence of the symmetric and general genus-zero F-conjectures. | [Weight construction](Audit/Attaching.lean) · [Equality in the quotient](Audit/FCurveSeparation.lean) · [Geometric deduction](Audit/Bridge.lean) |
| Corollary 1.2 | Derives the equivalence with the positive-genus statements from the specified directions of GKM (0.3) and (0.7) and the small stable cases, in characteristic different from two. | [GKM inputs and deduction](Audit/GKM.lean) |
| Lemmas 5.3 and 5.4 | Proves the cut inequalities and singleton equalities after splitting a repeated part. Proves the effective-boundary criterion in the rational Keel presentation and applies it to attaching coefficients. | [Graph ascent](Audit/GraphTails.lean) · [Effective Boundary Lemma](../n8-replay/lean/keel/EffectiveBoundary.lean) · [Application to attaching coefficients](KeelTailConsequences.lean) |
| Theorem 1.4 and Corollary 1.5 | Proves the strict-partition bound for general $k$. For $k=8$, imports the certified eight-point theorem and derives the symmetric genus-zero result for 3 through 44 markings and the unpointed result for genera 2 through 44 in characteristic different from two. | [Strict partitions](Audit/Partitions.lean) · [Eight-point geometric interpretation](GeometricEight.lean) · [Corollary 1.5](PaperConclusion.lean) |

## Verification of Theorem 1.1

Lean 4 with mathlib checks both directions of Theorem 1.1 from the geometric hypotheses stated in `Audit.Bridge.Geometry`. The equivalence concerns the general and symmetric genus-zero F-conjectures, each quantified over **all** numbers of markings $n\geq 4$. In the symmetric-to-general direction, the symmetric divisor may live on a space with more markings than the original divisor. [Theorem statement and proof](Audit/Bridge.lean#L55-L71)

* **What Lean proves.** Starting from the normalized rational coefficients of an F-nef divisor, Lean constructs positive attaching weights and an even periodic function, proves all of its four-part pairings are nonnegative, and matches the pairings of the original divisor. A separate theorem proves that the resulting attaching coefficients give exactly the original class modulo the rooted Keel relations. The geometric deduction then applies the symmetric conjecture to the constructed divisor and pulls nefness back. [Construction](Audit/Attaching.lean#L78-L117) · [Equality in the rational Keel quotient](Audit/FCurveSeparation.lean#L185-L221) · [Geometric deduction](Audit/Bridge.lean#L42-L71)
* **What the referee can check against the paper.** The geometric inputs assert that F-nef divisors admit the stated coefficient representatives, that the normalized even cyclic functions satisfying the pairing inequalities give symmetric F-nef divisors, that agreement of the prescribed pairings identifies the attaching pullback with the original divisor, and that pullback preserves nefness. Applying the Lean theorem to the actual moduli spaces uses these facts. [Exact hypotheses](Audit/Bridge.lean#L12-L39)

The core replay below checks `Audit.Bridge.symmetric_iff_general` with Lean's standard axioms. This theorem is independent of GKM and the eight-point computation. [Axiom check for Theorem 1.1](axioms.log#L64-L65) · [Replay commands](#reproduce-the-core-proof)

## Geometric hypotheses

Applying these deductions to the moduli spaces uses the geometric interpretation of the rational Picard presentation and the F-curve intersections, the representation of symmetric F-nef divisors by cyclic functions, the attaching-map formulas, preservation of nefness under pullback, and the implication from stratal boundary effectivity to nefness. The deduction through 44 also uses the three-point case and the established Strong F results for four through seven markings. The positive-genus part uses GKM (0.3) and the low-arity cases over an algebraically closed field of characteristic different from two. The hypotheses can be read directly in the declarations. [Divisor and pullback inputs](Audit/Bridge.lean) · [Boundary restriction and nefness](Audit/TailCorollaries.lean) · [Eight-point presentation](GeometricEight.lean) · [Positive-genus inputs](Audit/GKM.lean)

The semiampleness and Moon–Swinarski applications in the paper retain their literature arguments. The Lean companion uses the eight-point result in the rational Keel quotient proved by the archived computation. [Eight-point public declarations](../n8-replay/lean/atlasrows/CertifiedEight.lean)

## Reproduce the core proof

From the repository root, with elan installed, run

```sh
cd sections-1-5
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The last command checks 77 named declarations. It fails if a proof uses an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. Geometric hypotheses are parameters of the theorems. [Core verification transcript](axioms.log)

## Reproduce the companion proofs

To check Theorem 1.4 using Lemma 5.4, run the following from `sections-1-5/` after building the core project. This check only needs the rational Keel modules.

```sh
export MATHLIB_PROJECT="$PWD"
export KEEL_OLEANS="$PWD/.lake/build/keel"
BUILD_DIR="$KEEL_OLEANS" bash ../n8-replay/lean/keel/check.sh
bash check_companion.sh
```

For the final deduction through 44, complete the [eight-point replay](../n8-replay/README.md) and give the companion script the same build directory passed as the third argument to `rebuild-eight.sh`. From `sections-1-5/`, run

```sh
bash check_companion.sh /absolute/path/to/eight-point-build
```

This compiles `PaperConclusion.lean` against `Overnight.CertifiedEight.strong_F`. The resulting proofs of `strong_eight_geometric` and `corollary_1_5` also use `Lean.ofReduceBool` through the finite eight-point computation. [Companion verification transcript](companion.log)
