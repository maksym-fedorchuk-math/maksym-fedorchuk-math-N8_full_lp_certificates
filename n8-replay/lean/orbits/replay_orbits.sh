#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
  echo "Usage: bash replay_orbits.sh ASSEMBLED_RUN REPLAY_SOURCE SCRATCH" >&2
  exit 2
fi
run_dir=$(realpath "$1")
replay_source=$(realpath "$2")
mkdir -p "$3"
scratch_dir=$(realpath "$3")
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$source_dir"
python "$replay_source/support/check_support.py" "$run_dir" --dump-state "$scratch_dir/waves"
"${CXX:-g++}" -std=c++20 -O3 -fopenmp -march=native export_hints.cpp -o "$scratch_dir/export"
python export.py "$run_dir" "$scratch_dir/hints" "$scratch_dir/export"
lean -c "$scratch_dir/OrbitHints.c" OrbitHints.lean
leanc -O3 "$scratch_dir/OrbitHints.c" -o "$scratch_dir/verify"
python run_orbits.py "$run_dir" "$scratch_dir/waves" "$scratch_dir/hints" "$scratch_dir/verify" atlas
python run_orbits.py "$run_dir" "$scratch_dir/waves" "$scratch_dir/hints" "$scratch_dir/verify" prune
python negative_controls.py "$run_dir" "$scratch_dir/waves" "$scratch_dir/hints" "$scratch_dir/verify"
