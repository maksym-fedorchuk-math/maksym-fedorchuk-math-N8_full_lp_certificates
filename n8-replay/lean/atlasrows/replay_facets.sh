#!/usr/bin/env bash
set -euo pipefail

# LEAN_PATH must already provide FrontierLookup, AtlasComplete and their
# dependencies from this audit. Run with the audited Lean 4.19.0 toolchain.
# The first input is the output of the orbit-hint exporter.
if [[ $# != 2 ]]; then
  echo "Usage: $0 ORBIT_HINTS_DIRECTORY BUILD_DIRECTORY" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
cache=$(cd "$1" && pwd)
mkdir -p "$2"/{native,lib}
build=$(cd "$2" && pwd)
python "$here/prepare_facets.py" "$cache" "$build" --jobs 2
export LEAN_PATH="$build/lib:$build/native:$here:${LEAN_PATH:-}"
for source in FacetKernel FacetScanner; do
  lean -R "$here" -j1 -o "$build/lib/$source.olean" -c "$build/native/$source.c" "$here/$source.lean"
done
lean -R "$here/../orbits" -j1 -o "$build/lib/OrbitHints.olean" -c "$build/native/OrbitHints.c" "$here/../orbits/OrbitHints.lean"
leanc -O3 -DLEAN_EXPORTING -shared -fPIC "$build/native/FacetKernel.c" "$build/native/FacetScanner.c" -o "$build/native/libFacetScanner.so"
leanc -O3 -DLEAN_EXPORTING -shared -fPIC "$build/native/OrbitHints.c" -o "$build/native/libOrbitHints.so"
for source in FacetAddress FacetGeometric FacetCombine; do
  lean -j1 -R "$here" -o "$build/lib/$source.olean" "$here/$source.lean"
done
lean -j1 -Dinterpreter.prefer_native=true --plugin="$build/native/libFacetScanner.so" --plugin="$build/native/libOrbitHints.so"   -R "$here" -o "$build/lib/FacetAllGrades.olean" "$here/FacetAllGrades.lean"
lean -j1 -Dinterpreter.prefer_native=true --plugin="$build/native/libFacetScanner.so" --plugin="$build/native/libOrbitHints.so" \
  -R "$here" -o "$build/lib/FacetControls.olean" "$here/FacetControls.lean"
lean -j1 -R "$here" -o "$build/lib/FacetBinding.olean" "$here/FacetBinding.lean"
