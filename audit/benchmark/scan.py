"""Measure reference and candidate scanners with two link orders on one core."""
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys


def digest(path):
    with open(path, "rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(args, **kw):
    return subprocess.run(args, check=True, **kw)


cpu = os.getenv("CPU", "18")
sample = Path(sys.argv[1])
scalar = Path("benchmark/scalar.S").read_text().replace("ht_scan32", "baseline")
Path("build/scalar.S").write_text(scalar)
run(["gcc", "-c", "-o", "build/scalar.o", "build/scalar.S"])
result = dict(cpu=cpu, input=digest(sample), bytes=sample.stat().st_size,
              candidate=digest("build/rawscan.bin"), runs=[])
for order in ("scalar-first", "candidate-first"):
    objects = ["build/scalar.o", "build/scan.o"]
    if order == "candidate-first":
        objects.reverse()
    exe = "build/scan-" + order
    run(["gcc", "-O3", "-Wall", "-Wextra", "-Werror", "-o", exe, "benchmark/scan.c",
         *objects, "src/digits.S"])
    # The scanner itself is position independent. Locate it by its symbol.
    symbols = subprocess.check_output(["nm", "-S", exe], text=True)
    addr, size, _, _ = next(line.split() for line in symbols.splitlines()
                            if line.endswith(" T ht_scan32"))
    run(["objcopy", "-O", "binary", "-j", ".text", exe, "build/benchcode.bin"])
    sections = subprocess.check_output(["objdump", "-h", exe], text=True)
    base = next(line.split()[3] for line in sections.splitlines() if " .text " in line)
    offset = int(addr, 16) - int(base, 16)
    code = Path("build/benchcode.bin").read_bytes()[offset:offset + int(size, 16)]
    if code != Path("build/rawscan.bin").read_bytes():
        raise ValueError("linked instruction mismatch")
    with sample.open("rb") as stream:
        rows = subprocess.check_output(["taskset", "-c", cpu, exe], stdin=stream, text=True)
    timings = {"scalar": [], "candidate": []}
    signatures = set()
    for line in rows.splitlines():
        which, length, count, checksum, wall = line.split()
        signatures.add((length, count, checksum))
        timings[["scalar", "candidate"][int(which)]].append(float(wall))
    if len(signatures) != 1 or any(len(t) != 6 for t in timings.values()):
        raise ValueError("inconsistent results")
    result["runs"].append(dict(order=order, binary=digest(exe), count=int(count),
                               checksum=checksum, seconds=timings,
                               median={k: statistics.median(v) for k, v in timings.items()}))
print(json.dumps(result, indent=2))
