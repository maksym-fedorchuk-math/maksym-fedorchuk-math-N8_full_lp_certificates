#!/usr/bin/env bash
set -eu
if [ "$#" -ne 3 ]; then
    echo 'Usage: build.sh MATHLIB_LAKE_PROJECT FRONTIER_OLEAN_DIRECTORY RELABELLING_OLEAN_DIRECTORY' >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
frontier=$(cd "$2" && pwd)
relabel=$(cd "$3" && pwd)
cone=${CONE_OLEAN_DIR:-"$here/../cone"}
cd "$project"
mathlib=$(lake env printenv LEAN_PATH | python3 -c "import os,sys;print(':'.join(os.path.abspath(x) for x in sys.stdin.read().strip().split(':')))")
export LEAN_PATH="$frontier:$relabel:$cone:$mathlib"
cd "$here"
lean --root="$here" -j1 -o "$frontier/CriticalArchive.olean" "$here/CriticalArchive.lean"
lean --root="$here" -j1 -o "$frontier/CriticalOrbit.olean" "$here/CriticalOrbit.lean"
