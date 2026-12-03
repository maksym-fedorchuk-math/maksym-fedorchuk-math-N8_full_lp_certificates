#!/usr/bin/env bash
# Replay the concrete eight-marking Lean proof from job 3608536.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo 'Usage: bash rebuild-eight.sh ASSEMBLED_RUN BUILT_MATHLIB_PROJECT SCRATCH_DIRECTORY' >&2
  exit 2
fi
run=$(realpath "$1")
project=$(realpath "$2")
mkdir -p "$3"
work=$(realpath "$3")
src=$(cd -- "$(dirname -- "$0")" && pwd)
modules="$src/lean"
rows="$modules/atlasrows"
mkdir -p "$work"/{rows,cone,relabelling,keel,assembly}
mathpath=$(cd "$project" && lake env printenv LEAN_PATH | python3 -c 'import os,sys; print(os.pathsep.join(os.path.abspath(s) for s in sys.stdin.read().strip().split(os.pathsep) if s))')
export LEAN_PATH="$mathpath"
lean --version
# Preserve the existing table-checker's archive layout while validating the
# exact original run supplied in the first argument.
reference=$(mktemp -d "$work/input-view.XXXXXX")
mkdir "$reference/frontiers"
ln -s "$run" "$reference/run"
ln -s "$modules/deadends" "$reference/support"
ln -s "$src/checks/N8/reference/input-sha256.json" "$reference/input-sha256.json"
ln -s "$src/checks/N8/reference/frontier-lean.txt" "$reference/frontiers/frontier-lean.txt"
python "$src/checks/N8/check_table.py" "$src/checks/N8/stage-counts.csv" "$reference" "$src/checks/N8/3616550-console.txt"
python "$modules/critical/verify_critical.py" "$run" --lean-data "$reference/critical-witnesses.json"
cmp "$modules/critical/critical-witnesses.json" "$reference/critical-witnesses.json"

python "$modules/enumeration/build_all.py" "$run" "$work/frontiers" --mathlib-project "$project" --workers "${JOBS:-1}"
front="$work/frontiers/lib"
bash "$modules/cone/rebuild.sh" "$project" "$front" "$work/cone"
bash "$modules/relabelling/rebuild.sh" "$project" "$front" "$work/cone" "$work/relabelling"
CONE_OLEAN_DIR="$work/cone" bash "$modules/critical/build.sh" "$project" "$front" "$work/relabelling"
MATHLIB_PROJECT="$project" ENUM_OLEANS="$front" CONE_OLEANS="$work/cone" BUILD_DIR="$work/keel" bash "$modules/keel/check.sh"

export LEAN_PATH="$work/rows:$work/relabelling:$work/keel:$work/cone:$front:$mathpath"
for m in FrontierShapeLib FrontierLookup FrontierCoverage; do
  lean --root="$rows" -j1 -o "$work/rows/$m.olean" "$rows/$m.lean"
done
bash "$modules/orbits/replay_orbits.sh" "$run" "$reference" "$work/orbits"
hints="$work/orbits/hints"
waves="$work/orbits/waves"
bash "$rows/make_slot_witnesses.sh" "$run" "$hints" "$work/slots"
python "$rows/build_grades.py" "$hints" "$waves" "$work/grades"
cmp "$rows/grade-hashes.json" "$work/grades/grade-hashes.json"
export LEAN_PATH="$work/grades/lib:$LEAN_PATH"
bash "$rows/replay_facets.sh" "$hints" "$work/facets"
export LEAN_PATH="$work/facets/lib:$LEAN_PATH"
python "$rows/build_waves.py" "$work/waveproof"
bash "$rows/rebuild_positive.sh" "$project" "$work/slots" "$work/positive" \
  "$work/grades/lib" "$work/rows" "$work/relabelling" "$work/cone" "$front"

python "$modules/deadends/prepare_lean.py" "$run" "$waves" "$work/dictionary"
python "$modules/deadends/build.py" "$run" "$waves" "$work/dictionary" "$work/dead" "$project" "$front" --workers "${JOBS:-1}"
python "$modules/deadends/bind_sources.py" "$waves" "$work/dead" "$project" "$front" "$work/grades/lib" "$work/rows" --workers "${JOBS:-1}"

bash "$rows/recheck_assembly.sh" "$project" "$work/assembly" \
  "$work/dead/lib" "$work/positive/lib" "$work/waveproof/lib" "$work/grades/lib" "$work/facets/lib" \
  "$work/rows" "$work/relabelling" "$work/keel" "$work/cone" "$front"
