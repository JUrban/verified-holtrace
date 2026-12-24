#!/usr/bin/env python3
"""Compare archive lookup and export on simple repeated proof references."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("before", type=Path, help="holtrace-goals binary at 1fea51b")
parser.add_argument("after", type=Path, nargs="?", default=Path("build/holtrace-goals"))
parser.add_argument("--rounds", type=int, default=2)
args = parser.parse_args()
seed = Path("tests/request-first.50").read_bytes()
assert seed.count(b"\nt") == 1
programs = {"before": args.before, "after": args.after}
rows = []
result = {
    "cpu": sorted(os.sched_getaffinity(0)),
    "programs": {k: hashlib.sha256(path.read_bytes()).hexdigest() for k, path in programs.items()},
    "seed_sha256": hashlib.sha256(seed).hexdigest(),
    "results": rows
}


def measure(kind, role, count, ref, files):
    cmd = [programs[kind].resolve(), "--general", "--expect", "0", *files]
    start = time.perf_counter()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    _, status, usage = os.wait4(p.pid, 0)
    seconds = time.perf_counter() - start
    p.returncode = os.waitstatus_to_exitcode(status)
    out, err = p.communicate()
    if p.returncode or out != b"accepted 0 requests\n":
        raise RuntimeError((cmd, p.returncode, out, err))
    rows.append(dict(version=kind, role=role, claims=count, reference=ref,
                     seconds=round(seconds, 4), rss_kib=usage.ru_maxrss))


with tempfile.TemporaryDirectory() as d:
    header, trace = (Path(d)/x for x in ("header.50", "trace.50"))
    header.write_bytes(b"HOLTrace 1\n")
    for count in (20000, 40000, 80000):
        for ref, row in (("latest", b"S!\nt3\n"), ("first", b"S0\nt3\n")):
            trace.write_bytes(seed + row*(count-1))
            for role, files in (("goals", [trace, header]), ("proof", [header, trace])):
                for i in range(args.rounds):
                    for kind in (reversed(programs) if i % 2 else programs):
                        measure(kind, role, count, ref, files)
print(json.dumps(result, indent=2))
