#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
 echo 'Usage: make_slot_witnesses.sh RUN HINT_AND_ATLAS_DIRECTORY OUTPUT_DIRECTORY' >&2
 exit 2
fi
run_dir=$(realpath "$1")
hint_dir=$(realpath "$2")
mkdir -p "$3"
out_dir=$(realpath "$3")
src_dir=$(cd "$(dirname "$0")" && pwd)
cd "$src_dir"
python prepare_crit_index.py "$run_dir" ../critical/critical-witnesses.json "$out_dir"
"${CXX:-g++}" -O3 -march=native -fopenmp -std=c++20 export_slots.cpp -o "$out_dir/export"
"$out_dir/export" "$run_dir" "$hint_dir" "$out_dir"
