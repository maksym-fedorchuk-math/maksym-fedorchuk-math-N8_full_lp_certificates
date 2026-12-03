#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
if [[ $# == 1 ]]; then
  work=$(cd -- "$1" && pwd)
  KEEL_OLEANS="$work/keel"
  N8_LIBRARY_PATH="$work/assembly:$work/dead/lib:$work/positive/lib:$work/waveproof/lib:$work/grades/lib:$work/facets/lib:$work/rows:$work/relabelling:$work/keel:$work/cone:$work/frontiers/lib"
  COMPANION_BUILD=${COMPANION_BUILD:-"$work/paper-companion"}
elif [[ $# != 0 ]]; then
  echo "Usage: bash check_companion.sh [EIGHT_POINT_REBUILD_SCRATCH]" >&2
  exit 2
fi
cd -- "$source_dir"
: "${KEEL_OLEANS:?Set KEEL_OLEANS to the directory containing BoundaryCuts.olean}"
build_dir=${COMPANION_BUILD:-"$source_dir/.lake/build/companion"}
mkdir -p -- "$build_dir"
export COMPANION_PATH="$build_dir:$KEEL_OLEANS${N8_LIBRARY_PATH:+:$N8_LIBRARY_PATH}"
check_module() {
  local module=$1
  lake env bash -c 'export LEAN_PATH="$COMPANION_PATH:$LEAN_PATH"
    exec lean -j1 -o "$1/$2.olean" "$2.lean"' bash "$build_dir" "$module"
}
check_module KeelTailConsequences
if [[ -n ${N8_LIBRARY_PATH:-} ]]; then
  check_module GeometricEight
  check_module PaperConclusion
fi
