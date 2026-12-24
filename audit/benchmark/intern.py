"""Time the interning routine on declared application keys, in isolation."""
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


def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)


cpu = os.getenv("CPU", "18")
sample = Path(sys.argv[1])
result = dict(cpu=cpu, keys=digest(sample), bytes=sample.stat().st_size,
              bins=2**24, runs=[])
signature = set()
for first in ("base", "fast"):
    objs = ["build/intern.o", "build/fast.o"]
    if first == "fast":
        objs.reverse()
    exe = "build/intern-" + first + "-first"
    run("gcc", "-O3", "-Wall", "-Wextra", "-Werror", "-o", exe, "benchmark/intern.c", *objs)
    symbols = subprocess.check_output(["nm", "-S", exe], text=True)
    sections = subprocess.check_output(["objdump", "-h", exe], text=True)
    base = int(next(line.split()[3] for line in sections.splitlines() if " .text " in line), 16)
    run("objcopy", "-O", "binary", "-j", ".text", exe, "build/combined.bin")
    for fun, file in [("ht_intern64","intern"), ("ht_intern_fast","fast")]:
        addr, size, _, _ = next(line.split() for line in symbols.splitlines()
                                if line.endswith(" T " + fun))
        offset = int(addr, 16) - base
        code = Path("build/combined.bin").read_bytes()[offset:offset+int(size,16)]
        binary = "build/raw" + file + ".bin"
        if code != Path(binary).read_bytes():
            raise ValueError(f"{fun} identity")
        result[fun] = digest(binary)
    names = ["base", "fast", "ahead"]
    timings = {name: [] for name in names}
    for i in range(6):
        group = names if first == "base" else list(reversed(names))
        for mode in group[i%3:] + group[:i%3]:
            with sample.open("rb") as stream:
                row = subprocess.check_output(["taskset", "-c", cpu, exe, mode],
                                              text=True, stdin=stream)
            n, count, checksum, wall = row.split()
            signature.add((int(n),int(count),int(checksum)))
            if len(signature) != 1 or 8*int(n) != result["bytes"]:
                raise ValueError("ID sequence or count mismatch")
            timings[mode].append(float(wall))
    result["runs"].append(dict(first=first, times=timings,
        medians={k: statistics.median(v) for k,v in timings.items()}))
result["entries"],result["distinct"],result["checksum"] = signature.pop()
print(json.dumps(result, indent=2))
