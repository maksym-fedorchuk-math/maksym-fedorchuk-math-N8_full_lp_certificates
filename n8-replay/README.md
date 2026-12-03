# Eight-marking Lean replay

Job 3608536 used the full complementary LP at each covered candidate and strong dead-end pruning with the full marking-permutation action. Job 3616550 tested the surviving frontiers. Across 15,500,971 nonempty frontier representatives, none supports a nonzero effective design, even on a proper subset. The first empty frontier is at size 13.

The public declarations in `Overnight.CertifiedEight` are `cells` (the eight-marking case of Proposition 6.5 (numbered 6.6 in the previous draft)), `containment` (the cone inclusion over any ordered field), and `strong_F` (an effective boundary representative for every F-nef rational class in the eight-marking Keel presentation). The finite checks use Lean's native evaluator. [Lean statements](lean/atlasrows/CertifiedEight.lean) · [Axiom transcript](lean/atlasrows/assembly.log)

## Rebuild

Use little-endian x86-64 Linux with AVX2, an OpenMP-capable C++20 compiler, Bash, Python 3 with NumPy, SciPy and SymPy, and elan. Reserve about 20 GB of scratch space in addition to the Mathlib installation. The project pins Lean 4.19.0 and its Mathlib revision.

From a checkout of the release tag, run these commands. The immutable data snapshot contains 16 numbered parts of the original job ZIP. The commands verify the parts, reconstruct the ZIP, and extract the 572 run files and their SHA-256 inventory. The driver verifies these files, the stage counts, the certificates and the final public declarations.

```sh
cd n8-replay
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake exe cache get
work=$(mktemp -d "${TMPDIR:-/tmp}/n8-replay.XXXXXXXX")
proof_dir="$PWD"
mkdir "$work/parts"
curl -fL --retry 3 -o "$work/data-parts.tar.gz" \
  https://github.com/maksym-fedorchuk-math/maksym-fedorchuk-math-N8_full_lp_certificates/archive/52a8c90e398dcba5e0ec19edeb167e81a9e513a5.tar.gz
tar -xzf "$work/data-parts.tar.gz" -C "$work/parts" --strip-components=1
(cd "$work/parts" && sha256sum -c parts.sha256)
cat "$work"/parts/parts/Section6-job3608536-data.zip.* > "$work/Section6-job3608536-data.zip"
(cd "$work" && sha256sum -c "$proof_dir/job-data.sha256")
unzip -q "$work/Section6-job3608536-data.zip" -d "$work/data"
bash rebuild-eight.sh "$work/data/run" "$PWD" "$work/build"
```

A successful replay ends with `All three public declarations passed the axiom check.` The final transcript is in `$work/build/assembly/assembly.log`. The original complete rebuild transcript and the surviving-frontier job output are also included. [Complete rebuild](checks/N8/clean-build.log) · [Frontier job](checks/N8/3616550-console.txt) · [Stage counts](checks/N8/stage-counts.csv)
