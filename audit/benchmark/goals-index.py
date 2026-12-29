#!/usr/bin/env python3
"""Compare the previous and indexed readers on the same core and inputs.

Build holtrace-goals in both trees and make reference in the current tree.
Run taskset -c CPU python3 benchmark/goals-index.py OLD/build/holtrace-goals.
Only the indexed build handles the later HOL Light export.
"""
from hashlib import file_digest
from pathlib import Path
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time

if len(sys.argv) != 2 or len(os.sched_getaffinity(0)) != 1:
    raise SystemExit("use taskset -c CPU python3 benchmark/goals-index.py OLD/build/holtrace-goals")
old = Path(sys.argv[1]).resolve()
os.chdir(Path(__file__).resolve().parents[1])
programs = {"previous": old, "indexed": Path("build/holtrace-goals")}
proof = Path("build/hol_lib.50")
stock, current = Path("tests/real-requests.50"), Path("tests/real-current.50")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def measure(which, spec):
    args = [programs[which], "--expect", "4", spec, proof]
    with tempfile.TemporaryFile() as output:
        start = time.monotonic_ns()
        run = subprocess.Popen(args, stdout=output, stderr=output)
        _, status, usage = os.wait4(run.pid, 0)
        elapsed = (time.monotonic_ns() - start) / 1e9
        run.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        out = output.read()
        if run.returncode or out != b"accepted 4 requests\n":
            raise SystemExit(f"{args} failed with {run.returncode}, {out!r}")
    print(spec.name, which, elapsed, usage.ru_maxrss, file=sys.stderr, flush=True)
    return dict(program=which, wall_s=elapsed, user_s=usage.ru_utime,
                system_s=usage.ru_stime, rss_KiB=usage.ru_maxrss)


report = dict(cpu=next(iter(os.sched_getaffinity(0))),
              executable_sha256={k: digest(v) for k, v in programs.items()},
              input_sha256={str(p): digest(p) for p in (proof, stock, current)})
# Hash the three inputs before timing. Search for fresh hints on every run.
pairs, ratios = [], []
for i in range(4):
    pair = [measure(k, stock) for k in (reversed(programs) if i % 2 else programs)]
    pairs.append(pair)
    times = {r["program"]: r["wall_s"] for r in pair}
    ratios.append(times["previous"] / times["indexed"])
report[stock.name] = dict(pairs=pairs, median_speedup=statistics.median(ratios),
                          median_s={k: statistics.median(r["wall_s"] for p in pairs
                                                        for r in p if r["program"] == k)
                                    for k in programs})
runs = [measure("indexed", current) for _ in range(4)]
report[current.name] = dict(runs=runs, median_s=statistics.median(r["wall_s"] for r in runs))
print(json.dumps(report, indent=2))
