"""Measure finding declaration records, excluding parsing the names and checking the proof."""
import json
from statistics import median
import subprocess
from run import digest, machine

info = machine()
program = "build/hint-scan-test"
source = "build/fermat-pruned.50"
fingerprint = digest(source)
if fingerprint != "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36":
    raise ValueError("unexpected proof")
output = subprocess.check_output([program, source], text=True)
rows = []
for row in output.splitlines():
    group, mode, n, wall = row.split()
    if int(n) != 3583 or float(wall) <= 0:
        raise ValueError("unexpected scan result")
    rows.append(dict(group=int(group), mode=int(mode), positions=int(n), seconds=float(wall)))
if [(r["group"], r["mode"]) for r in rows] != [(i+1, (i+j)%2) for i in range(5) for j in range(2)]:
    raise ValueError("unexpected scan order")
if digest(source) != fingerprint:
    raise ValueError("input changed")
print(json.dumps(dict(**info, program=program, sha256=digest(program),
                      source=source, source_sha256=fingerprint, rows=rows,
                      methods=["memchr", "next_declaration"],
                      medians=[median(r["seconds"] for r in rows if r["mode"] == j)
                               for j in (0, 1)]), indent=2))
