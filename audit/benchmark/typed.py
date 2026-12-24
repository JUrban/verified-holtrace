"""Alternate the reference and the extended checker on the same core."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess

trace = Path("build/prime.50")
binary = Path("build/typed")
reference = Path("build/holtrace-20261122/holtrace-verify")
cpu = int(os.environ.get("CPU", "17"))
os.sched_setaffinity(0, {cpu})


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def measure(which):
    args = [reference, "--latency"] if which == "C" else [binary, "--latency", "prime", trace]
    with trace.open("rb") as f:
        p = subprocess.run(["build/measure", *args], stdin=f, check=True, capture_output=True, timeout=30)
    expected = (b"verified 2398513 bytes, 359399 lines, 597 types, 176338 terms, "
                b"91068 infs, 91068 thms, 6 typedefs\n") if which == "C" else (
                b"accepted prime statement in trace context\n")
    assert p.stdout == expected, p.stdout
    wall, minor, user, system, rss = p.stderr.split()
    return dict(wall_s=float(wall), minor_faults=int(minor), user_s=float(user),
                system_s=float(system), rss_kib=int(rss))


assert digest(trace) == "dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631"
data = {"C": dict(exe=digest(reference)),
        "typed": dict(exe=digest(binary), code=digest(binary.with_suffix(".bin")))}
for key, row in data.items():
    measure(key)
    row["samples"] = []
for k in range(25):
    for key in (list(data) if k % 2 == 0 else reversed(data)):
        data[key]["samples"].append(measure(key))
for row in data.values():
    row["median"] = {k: statistics.median(r[k] for r in row["samples"]) for k in row["samples"][0]}
    row["peak_kib"] = max(r["rss_kib"] for r in row["samples"])
    row["speedup_vs_c"] = data["C"]["median"]["wall_s"] / row["median"]["wall_s"]
print(json.dumps(dict(cpu=cpu, machine=platform.machine(), trace=digest(trace), runs=data), indent=2))
