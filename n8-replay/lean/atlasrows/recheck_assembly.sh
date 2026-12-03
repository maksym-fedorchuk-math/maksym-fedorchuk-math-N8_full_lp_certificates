#!/usr/bin/env bash
set -euo pipefail
if [[ $# -lt 3 ]]; then
  echo "Usage: recheck_assembly.sh MATHLIB_PROJECT BUILD_DIR INPUT_OLEAN_DIR..." >&2
  exit 2
fi
project=$(realpath "$1")
mkdir -p "$2"
build=$(realpath "$2")
shift 2
input_path=""
for dir in "$@"; do
  test -d "$dir"
  input_path+=$(realpath "$dir"):
done
rows=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
orbit=$(realpath "$rows/../orbits")
cd "$project"
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$input_path$mathlib_path"
{
  lean --version
  for name in PositiveTrace PositivePrimal EntryMeaning IndexAssembly BindingLogic JobEvidence WaveReduction CertifiedEight; do
    case "$name" in
      PositiveTrace|PositivePrimal) dir="$orbit" ;;
      *) dir="$rows" ;;
    esac
    echo "Checking $name"
    lean -j1 -R "$dir" -o "$build/$name.olean" "$dir/$name.lean"
  done
} 2>&1 | tee "$build/assembly.log"
python3 - "$build/assembly.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text()
expected = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"}
for theorem in ("cells", "containment", "strong_F"):
    name = f"Overnight.CertifiedEight.{theorem}"
    match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", log)
    if match is None:
        raise SystemExit(f"Missing axiom transcript for {name}")
    found = {item.strip() for item in match.group(1).split(",")}
    if found != expected:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(found)}")
print("All three public declarations passed the axiom check.")
PY
