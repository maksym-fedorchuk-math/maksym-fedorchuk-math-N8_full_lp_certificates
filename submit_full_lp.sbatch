#!/bin/bash
#SBATCH --job-name=N8_PBD_LP
#SBATCH --ntasks=250
#SBATCH --cpus-per-task=1
#SBATCH --mem-per-cpu=4G
#SBATCH --time=01:00:00
#SBATCH --mail-user=fedorchm@bc.edu
#SBATCH --mail-type=BEGIN,END,FAIL
#SBATCH --output=N8_PBD_LP_%j.log

set -eo pipefail
pkg=${SLURM_SUBMIT_DIR:-$PWD}
support=
critical=
resume=
while (( $# )); do
    case "$1" in
        --support-test) support=${2:?expected anchored or unanchored} ;;
        --critical-policy) critical=${2:?expected full-complementary-lp or catalogue-membership} ;;
        --resume) resume=${2:?expected original output directory} ;;
        *) echo "Unknown option $1" >&2; exit 2 ;;
    esac
    shift 2
done
if [[ -n "$resume" ]]; then
    out=$(cd "$resume" && pwd -P)
else
    support=${support:-anchored}
    critical=${critical:-full-complementary-lp}
    case "$support" in anchored|unanchored) ;; *) echo 'Invalid support mode' >&2; exit 2 ;; esac
    case "$critical" in full-complementary-lp|catalogue-membership) ;; *) echo 'Invalid criticality mode' >&2; exit 2 ;; esac
    root=${ANTON_OUTPUT_ROOT:-/projects/fconj/anton_runs}
    mkdir -p "$root"
    root=$(cd "$root" && pwd -P)
    out="$root/N8_${support}_${critical}_${SLURM_JOB_ID:?submit with sbatch}"
    mkdir "$out"
fi
echo "RUN START $(date -u +%FT%TZ) | job=$SLURM_JOB_ID | ranks=$SLURM_NTASKS | output=$out"
trap 'rc=$?; echo "RUN END $(date -u +%FT%TZ) | exit=$rc | output=$out"' EXIT

exec 9>"$out/launcher.lock"
flock -n 9 || { echo "Another launcher is using $out" >&2; exit 1; }
module purge
module load miniconda
condabase=$(conda info --base)
source "$condabase/etc/profile.d/conda.sh"
conda activate "${ANTON_CONDA_ENV:-/home/fedorchm/fnef3}"
module load openmpi
set -u
export PYTHONUNBUFFERED=1 PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PMIX_MCA_psec="${ANTON_PMIX_PSEC:-native}"

if [[ -z "$resume" ]]; then
    cp -a "$pkg/code" "$pkg/tools" "$out/"
    if [[ "$critical" == catalogue-membership ]]; then
        cp "$pkg/criticals_N8.validated.json" "$out/criticals.validated.json"
    fi
    # Record the mode before setup so the same job can be resumed during a build.
    printf '%s\n%s\n' "$support" "$critical" > "$out/run-modes"
else
    [[ -r "$out/run-modes" && -r "$out/code/critical_proofs.py" ]] || { echo 'Use a checkpoint from this package.' >&2; exit 2; }
    mapfile -t modes < "$out/run-modes"
    [[ ${support:-${modes[0]}} == "${modes[0]}" && ${critical:-${modes[1]}} == "${modes[1]}" ]] || { echo 'The requested modes differ from the saved checkpoint.' >&2; exit 2; }
    support=${modes[0]}
    critical=${modes[1]}
fi
cd "$out"
if [[ ! -e native-build-complete ]]; then
    python tools/build_native.py --force
    for helper in disk_ops finalize_ops; do
        "${ANTON_CXX:-g++}" -O3 -std=c++17 "code/$helper.cpp" -o "code/$helper"
    done
    touch native-build-complete
fi
classify_rows=256
if [[ "$critical" == catalogue-membership ]]; then
    echo 'db54d6fcb67e6f67273726b60a5f48ba40a93582660d6ca5467050b1c884579c  criticals.validated.json' | sha256sum -c -
    classify_rows=8192
fi
export PYTHONPATH="$out/code${PYTHONPATH:+:$PYTHONPATH}"
export ANTON_SAGE_RUNTIME_ROOT="$out/runtime/job-$SLURM_JOB_ID"
mkdir -p "$ANTON_SAGE_RUNTIME_ROOT"
srun --mpi=pmix --ntasks="$SLURM_NTASKS" --cpus-per-task=1 --cpu-bind=cores --kill-on-bad-exit=1 \
    "$(command -v python)" -u "$out/code/sage_mpi_runner.py" "$out/code/anton_disk_pipeline.py" \
    --n 8 --mpi --output-dir "$out" --helper "$out/code/disk_ops" --kernel-backend sage \
    --support-test "$support" --critical-policy "$critical" --lp-backend highspy \
    --classify-rows "$classify_rows" | python -u "$out/tools/anton_log.py" --run-dir "$out"
