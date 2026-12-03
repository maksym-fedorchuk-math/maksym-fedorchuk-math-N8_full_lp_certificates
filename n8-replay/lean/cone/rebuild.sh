#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 3 ]]; then
  echo "Usage: rebuild.sh MATHLIB_PROJECT ENUM_OLEAN_DIR BUILD_DIR" >&2
  exit 2
fi
mathlib_project=$(realpath "$1")
enum_lib=$(realpath "$2")
mkdir -p "$3"
build_dir=$(realpath "$3")
source_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
test -f "$enum_lib/RealWaves.olean"
cd "$mathlib_project"
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$enum_lib:$mathlib_path"
{
  lean --version
  for module in FiniteOpt Counterexample ExtremeRay Alternatives Separator PaperStep NormalizedSlice N8Geometry N8Conclusion; do
    echo "Checking $module"
    lean -j1 -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
  done
} 2>&1 | tee "$build_dir/cone.log"
