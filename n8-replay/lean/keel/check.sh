#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
project_dir=$(cd -- "${MATHLIB_PROJECT:?Set MATHLIB_PROJECT to the pinned Mathlib project}" && pwd)
if [[ -n ${BUILD_DIR:-} ]]; then
  mkdir -p -- "$BUILD_DIR"
  output_dir=$(cd -- "$BUILD_DIR" && pwd)
else
  output_dir=$(mktemp -d)
  trap 'rm -rf -- "$output_dir"' EXIT
fi
modules=(KeelBalance KeelMoves EffectiveBoundary BoundaryCuts RationalFeasibility)
paths="$output_dir"
if [[ -n ${ENUM_OLEANS:-} || -n ${CONE_OLEANS:-} ]]; then
  enum_dir=$(cd -- "${ENUM_OLEANS:?Set ENUM_OLEANS to the frontier build lib directory}" && pwd)
  cone_dir=$(cd -- "${CONE_OLEANS:?Set CONE_OLEANS to the cone rebuild output directory}" && pwd)
  paths="$paths:$cone_dir:$enum_dir"
  modules+=(PrimalEffectivity N8Picard)
fi
cd -- "$project_dir"
lean --version
for module in "${modules[@]}"; do
  echo "Checking $module"
  LEAN_PATH="$paths${LEAN_PATH:+:$LEAN_PATH}" lake env lean --root="$source_dir" -j1 \
    -o "$output_dir/$module.olean" "$source_dir/$module.lean"
done
