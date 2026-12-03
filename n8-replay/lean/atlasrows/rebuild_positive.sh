#!/usr/bin/env bash
set -euo pipefail
if [[ $# -lt 4 ]]; then
  echo "Usage: rebuild_positive.sh MATHLIB_PROJECT RAW_SLOTS BUILD_DIR IMPORT_DIR [IMPORT_DIR ...]" >&2
  exit 2
fi
project=$(realpath "$1")
raw=$(realpath "$2")
mkdir -p "$3/lib"
build=$(realpath "$3")
shift 3
src=$(cd -- "$(dirname -- "$0")" && pwd)
imports="$build/lib"
for dir in "$@"; do
  imports="$imports:$(realpath "$dir")"
done
cd "$project"
export LEAN_PATH="$imports:$(lake env printenv LEAN_PATH)"
compile() {
  local dir=$1 module=$2
  lean -j1 --root="$dir" -o "$build/lib/$module.olean" "$dir/$module.lean"
}
native_source() {
  local dir=$1 module=$2
  lean -j1 --root="$dir" -c "$build/$module.c" "$dir/$module.lean"
}
lean --version
compile "$src/../orbits" OrbitHints
native_source "$src/../orbits" OrbitHints
leanc -O3 -DLEAN_EXPORTING -shared -fPIC "$build/OrbitHints.c" -o "$build/libOrbitHints.so"
for m in SlotWord SlotBits PositiveEncoding PositiveSlotCore PositiveSlotCheck SlotRuntime; do
  echo "Checking $m"
  compile "$src" "$m"
done
for m in SlotWord PositiveEncoding GradeCore SlotRuntime; do
  native_source "$src" "$m"
done
leanc -O3 -DLEAN_EXPORTING -shared -fPIC "$build/SlotWord.c" "$build/PositiveEncoding.c" \
  "$build/GradeCore.c" "$build/SlotRuntime.c" -o "$build/libSlotRuntime.so"

python "$src/prepare_positive.py" "$raw" "$build"
python "$src/positive_manifest.py" "$raw" "$build" "$build/positive-manifest.json"
python "$src/build_pos_pages.py" "$build" data --jobs "${JOBS:-2}"
python "$src/generate_pos_table.py" "$build"
compile "$build/data" PositiveLookupData
for m in PositiveRawDb PositiveFastSound PositiveSemantics; do
  echo "Checking $m"
  compile "$src" "$m"
done
echo "Checking every positive slot"
lean -j1 -Dinterpreter.prefer_native=true --plugin="$build/libSlotRuntime.so" --plugin="$build/libOrbitHints.so" \
  --root="$src" -o "$build/lib/PositiveChecked.olean" "$src/PositiveChecked.lean"
compile "$src" PositiveSlots
lean -j1 -Dinterpreter.prefer_native=true --plugin="$build/libOrbitHints.so" --root="$src" \
  -o "$build/lib/PositiveControls.olean" "$src/PositiveControls.lean"
