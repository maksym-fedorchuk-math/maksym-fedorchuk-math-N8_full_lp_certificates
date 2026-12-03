# N=8 full complementary LP and selectable support test

Start a fresh run to switch the support or criticality predicate. The launcher defaults to full LP criticality and anchored support. For the closest comparison with the previous 3,878-entry catalogue run, select catalogue membership and unanchored support.

## Verified eight-marking replay

The full-LP run with strong dead ends (job 3608536) and the frontier check (job 3616550) are deposited with the Lean proof. The replay checks 15,500,971 nonempty frontier representatives and proves that every F-nef rational class in the eight-marking Keel presentation has an effective boundary representative. [Replay instructions and certificates](n8-replay/README.md) · [Versioned job data](https://github.com/maksym-fedorchuk-math/maksym-fedorchuk-math-N8_full_lp_certificates/tree/52a8c90e398dcba5e0ec19edeb167e81a9e513a5)

## Conditional Lean certification of Sections 1–5

The companion project proves the attaching-weight construction, graph ascent and strict-partition bound. Its geometric deductions take the Picard presentation, attaching formulas and positivity results as explicit inputs. The final proof imports the certified eight-point theorem to derive Corollary 1.5 through genus 44. [Assumptions and build instructions](sections-1-5/README.md) · [Final Lean statements](sections-1-5/PaperConclusion.lean)

## Acknowledgment

The enumeration code in this repository is based on Anton Mellit's original April 2024 code.

## Licensing

The source archive includes no license for the Mellit-derived project code. No project-wide license is specified. The bundled nauty 2.8.8 distribution carries its own copyright and license notices in [COPYRIGHT](code/vendor/nauty2_8_8/COPYRIGHT) and [LICENSE-2.0.txt](code/vendor/nauty2_8_8/LICENSE-2.0.txt).

## Submit

Run the following commands from the repository root on a Slurm cluster. The launcher is configured for the author's cluster. Before submitting elsewhere, set `ANTON_CONDA_ENV` to your Sage/MPI environment and `ANTON_OUTPUT_ROOT` to a writable run directory. Adapt the module names if needed. The examples disable the launcher's default email notifications. To receive notifications yourself, replace `--mail-type=NONE` with `--mail-user=YOUR_EMAIL --mail-type=BEGIN,END,FAIL`.

For anchored support and full LP criticality (the defaults), run

```bash
sbatch --mail-type=NONE submit_full_lp.sbatch
```

For unanchored support and full LP criticality, run

```bash
sbatch --mail-type=NONE submit_full_lp.sbatch --support-test unanchored
```

For unanchored support and the previous catalogue, run

```bash
sbatch --mail-type=NONE submit_full_lp.sbatch --support-test unanchored --critical-policy catalogue-membership
```

All four combinations use the same canonical generation, all-parent coverage, 119 divisors, no cyclic shortcut and no rank rejection. Each fresh submission creates its own output directory. The job requests 250 MPI ranks and one hour. Full LP classification can span many allocations. Committed batches survive timeout.

To resume, set `RUN` to the original output path printed at RUN START. The launcher reads both modes from that run.

```bash
RUN=/path/to/original/run
sbatch --mail-type=NONE submit_full_lp.sbatch --resume "$RUN"
```

## Support and deadends

Let P be the parent, T the surviving labelled extension divisors for this wave, U their union and K the saved integer kernel basis. Both modes look for a nonnegative relation among the rows of K indexed by U.

- **Anchored** requires a positive coefficient on every divisor in P. The integer deadend separator satisfies Kᵢz ≥ 0 for all i in U and Kᵢz > 0 for some i in P.
- **Unanchored** accepts any nonzero nonnegative relation in U. Equivalently its coefficients can sum to one. A relation can use a proper subset of P or use only T. This is Anton’s original `supports_PBD(P ∪ T)` decision. Its integer deadend separator satisfies Kᵢz ≥ 1 for every i in U.

The support wave archives retain the tested masks and exact deadend separators. A childless surviving parent gets an integer support witness in the selected mode. In unanchored mode zeros in that witness identify unused parent divisors. The positive support is the set of indices with positive coefficients. The per-stage maximal audit checks the complementary LP on the exported maximal parent. A support witness by itself makes no claim of minimality.

At a fixed P and T, every anchored witness also satisfies the unanchored test. The unanchored cascade can keep parents removed by the anchored cascade. Changing the predicate requires starting from size 1 to recover those branches.

## Criticality and certificates

Full LP mode classifies each **covered canonical candidate** before the first deadend wave of its size. The worker solves the complete complementary LP on the original 1,701 F-curve rows and 119 divisor columns, fixing the candidate coordinates to zero. HiGHS reuses its model between candidates. A feasible candidate requires an exactly verified integer complementary point. An infeasible candidate requires a verified nonnegative, nonzero integer Farkas vector. Sage/PPL is the fallback when numerical proposals do not yield an exact alternative. A missing proof halts the batch. Coverage rejections do not enter this LP, and retries can repeat uncommitted solves.

Catalogue mode uses exact canonical membership in the included 3,878-entry report from the prior run. It reverifies all input certificates on startup. Unlisted covered cells survive the criticality filter in this mode. Maximals receive their independent complementary criticality review in both modes.

Each completed stage publishes `size-XXX/critical.npy` and `size-XXX/critical-certificates.jsonl` in matching order. A record contains the canonical divisor indices and sparse pairs of zero-based F-curve row indices and positive integer multipliers. For the signed matrix M used here the verifier checks y ≥ 0, y ≠ 0 and (Mᵀy)ᵢ ≥ 0 for i outside the cell. This contradicts Mx ≤ −1 for any complementary x ≥ 0 vanishing on the cell. The run manifest identifies the matrix and divisor ordering.

Critical proofs for an unfinished stage are committed in the classification journal together with each batch's decisions. The final JSONL is ordered by candidate row regardless of MPI completion order. The compact log prints one per-size criticality line with the covered, full LP call and certificate counts, plus numbered cascade waves. The full LP count measures committed primary classification solves. Certificate recovery and the independent maximal review can invoke additional solvers.

Run these read-only checks from the repository root with the project environment active. Set `RUN` to a completed run or a frozen checkpoint.

```bash
RUN=/path/to/original/run
python tools/verify_critical_proofs.py "$RUN"
python tools/verify_support_proofs.py "$RUN" --show-first
```
