#!/usr/bin/env python3
"""Display the disk pipeline's stdout in Anton's compact size/wave format."""
import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path


TIMESTAMP = re.compile(r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ ")
START_SIZE = re.compile(r"SIZE (\d+): parents=([\d,]+); extensions=([\d,]+);")
TEST_WAVE = re.compile(r"SIZE (\d+) cascade wave (\d+): testing ([\d,]+) parents$")
COMMIT_WAVE = re.compile(
    r"SIZE (\d+) wave (\d+) committed: new_dead=([\d,]+); removed_children=([\d,]+); "
    r"pending=([\d,]+); alive=([\d,]+)$"
)
END_SIZE = re.compile(
    r"SIZE (\d+) COMPLETE: (\[[\d, ]+\]); counts=\{'critical': (\d+), 'deadends': (\d+), "
    r"'maximal': (\d+)\}; session_round=([\d.]+)s$"
)
QUIET = re.compile(
    r"^(?:STORAGE |RECLAIM |FINALIZE index:|CHECKPOINT (?:scan:|size \d+ generation scan:)"
    r"|Building exact N=|N=\d+; divisors=|WITNESS CACHE |LP backend=|FAST-WITNESS |CRITICAL POLICY:"
    r"|SIZE \d+(?: FINALIZE\b| classification:|: (?:preserved generation batches=|distinct canonical candidates="
    r"|all-parent coverage=|checkpoint committed;)))"
    r"|^SIZE \d+ .*: (?:completed new batches=|complete; new batches=)"
)
KEYS = ("maximal", "deadends", "critical")


def previous_totals(run_dir, size):
    if size == 1:
        return Counter()
    if run_dir is not None:
        path = run_dir / f"size-{size - 1:03d}" / "summary.json"
        try:
            counts = json.loads(path.read_text())["cumulative_counts"]
            return Counter({k: int(counts[k]) for k in KEYS})
        except (OSError, ValueError, KeyError, TypeError):
            pass
    return None


def display(lines, run_dir):
    totals = None
    last_size = 0
    testing = {}
    for raw in lines:
        line = raw.rstrip("\r\n")
        if line.startswith("RUN START "):
            totals, last_size = None, 0
            testing.clear()
            if " | output=" in line:
                run_dir = Path(line.rsplit(" | output=", 1)[1])
        if not TIMESTAMP.match(line):
            if not line.startswith("cpu-bind=MASK") and line:
                print(line)
            continue
        msg = TIMESTAMP.sub("", line, count=1)
        match = START_SIZE.match(msg)
        if match:
            size, parents, extensions = match.groups()
            print(f"size {size}  parents={parents}  extensions={extensions}")
            continue
        match = TEST_WAVE.fullmatch(msg)
        if match:
            size, wave, tested = match.groups()
            testing[size, wave] = tested
            continue
        match = COMMIT_WAVE.fullmatch(msg)
        if match:
            size, wave, dead, removed, pending, alive = match.groups()
            tested = testing.pop((size, wave), None)
            progress = f"  tested={tested}" if tested is not None else ""
            print(f"size {size} wave {wave}{progress}  new_dead={dead}  removed={removed}  pending={pending}  alive={alive}")
            continue
        match = END_SIZE.fullmatch(msg)
        if match:
            size_text, counters, critical, dead, maximal, elapsed = match.groups()
            size = int(size_text)
            counts = {"maximal": int(maximal), "deadends": int(dead), "critical": int(critical)}
            if totals is None or size != last_size + 1:
                totals = previous_totals(run_dir, size)
            print(f"{size} {counters} total time {elapsed} s")
            if totals is None:
                # Partial logs without a checkpoint only establish this round's counts.
                print("round max/dead/crit", *(counts[k] for k in KEYS))
            else:
                totals.update(counts)
                print("max/dead/crit", *(totals[k] for k in KEYS))
            last_size = size
            continue
        if not QUIET.search(msg):
            print(line)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", type=Path, help="Checkpoint for totals when displaying a partial log")
    args = parser.parse_args()
    try:
        display(sys.stdin, args.run_dir)
    except KeyboardInterrupt:
        pass
