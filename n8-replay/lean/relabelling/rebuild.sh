#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 4 ]]; then
  echo 'Usage: rebuild.sh MATHLIB_PROJECT ENUM_OLEAN_DIR CONE_OLEAN_DIR BUILD_DIR' >&2
  exit 2
fi
project=$(realpath "$1")
enum_lib=$(realpath "$2")
cone_lib=$(realpath "$3")
mkdir -p "$4"
build_dir=$(realpath "$4")
src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
orbits=$(cd "$src/../orbits" && pwd)
cd "$project"
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$enum_lib:$cone_lib:$mathlib_path"
test -f "$enum_lib/RealWaves.olean"
test -f "$cone_lib/N8Geometry.olean"
{
  lean --version
  for module in PartitionRelabel SupportRelabel ArchivedOrbit AnchorRelabel CurveRelabel; do
    echo "Checking $module"
    lean -j1 -R "$src" -o "$build_dir/$module.olean" "$src/$module.lean"
  done
  lean -j1 -R "$orbits" -o "$build_dir/OrbitHints.olean" -c "$build_dir/OrbitHints.c" "$orbits/OrbitHints.lean"
  lean -j1 -R "$src" -o "$build_dir/AtlasActions.olean" -c "$build_dir/AtlasActions.c" "$src/AtlasActions.lean"
  leanc -O3 -shared -fPIC "$build_dir/AtlasActions.c" "$build_dir/OrbitHints.c" -o "$build_dir/libAtlasActions.so"
  lean -j1 --load-dynlib="$build_dir/libAtlasActions.so" -R "$src" -o "$build_dir/AtlasFinite.olean" "$src/AtlasFinite.lean"
  for module in AtlasTransfer AtlasSoundness AtlasComplete AtlasBijection; do
    echo "Checking $module"
    lean -j1 -R "$src" -o "$build_dir/$module.olean" "$src/$module.lean"
  done
} 2>&1 | tee "$build_dir/relabelling.log"
