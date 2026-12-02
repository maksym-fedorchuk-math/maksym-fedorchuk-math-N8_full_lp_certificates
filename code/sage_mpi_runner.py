#!/usr/bin/env python3
"""Give each rank project-backed Sage caches, then import Sage before MPI."""
import os
from pathlib import Path
import runpy
import tempfile


def configure_runtime():
    root = os.environ.get("ANTON_SAGE_RUNTIME_ROOT")
    if not root:
        return  # Standalone callers can still explicitly set DOT_SAGE.
    rank = next((os.environ[k] for k in
                 ("SLURM_PROCID", "OMPI_COMM_WORLD_RANK", "PMI_RANK")
                 if k in os.environ), "0")
    base = Path(root).resolve() / f"rank-{int(rank):05d}"
    for variable, name in (("DOT_SAGE", "sage"),
                           ("XDG_CACHE_HOME", "cache"),
                           ("MPLCONFIGDIR", "matplotlib")):
        directory = base / name
        directory.mkdir(parents=True, exist_ok=True)
        os.environ[variable] = str(directory)
    with tempfile.TemporaryFile(dir=os.environ["DOT_SAGE"]) as probe:
        probe.write(b"Sage runtime write check\n")
        probe.flush()


configure_runtime()
import sage.all
runpy.run_module("mpi4py", run_name="__main__", alter_sys=True)
