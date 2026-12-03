# Eight-marking Lean replay

Job 3608536 used the full complementary LP at each covered candidate and strong dead-end pruning with the full marking-permutation action. Job 3616550 tested the surviving frontiers. Across 15,500,971 nonempty frontier representatives, none supports a nonzero effective design, even on a proper subset. The first empty frontier is at size 13.

The public declarations in `Overnight.CertifiedEight` are `cells` (Proposition 6.6 at eight markings), `containment` (the cone inclusion over any ordered field), and `strong_F` (an effective boundary representative for every F-nef rational class in the eight-marking Keel presentation). The finite checks use Lean's native evaluator. [Lean statements](lean/atlasrows/CertifiedEight.lean) · [Axiom transcript](lean/atlasrows/assembly.log)

## Rebuild

Use little-endian x86-64 Linux with AVX2, an OpenMP-capable C++20 compiler, Bash, Python 3 with NumPy, SciPy and SymPy, and elan. Reserve about 20 GB of scratch space in addition to the Mathlib installation. The project pins Lean 4.19.0 and its Mathlib revision.

From a checkout of the release tag, run these commands. The download contains the 572 original files from job 3608536 and their SHA-256 inventory. The driver verifies these files, the stage counts, the certificates and the final public declarations.

```sh
cd n8-replay
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake exe cache get
work=$(mktemp -d "${TMPDIR:-/tmp}/n8-replay.XXXXXXXX")
curl -fL --retry 3 -o "$work/Section6-job3608536-data.zip" \
  https://github.com/maksym-fedorchuk-math/maksym-fedorchuk-math-N8_full_lp_certificates/releases/download/n8-replay-3608536-v1/Section6-job3608536-data.zip
(cd "$work" && sha256sum -c "$OLDPWD/job-data.sha256")
unzip -q "$work/Section6-job3608536-data.zip" -d "$work/data"
bash rebuild-eight.sh "$work/data/run" "$PWD" "$work/build"
```

A successful replay ends with `All three public declarations passed the axiom check.` The final transcript is in `$work/build/assembly/assembly.log`. The original complete rebuild transcript and the surviving-frontier job output are also included. [Complete rebuild](checks/N8/clean-build.log) · [Frontier job](checks/N8/3616550-console.txt) · [Stage counts](checks/N8/stage-counts.csv)
