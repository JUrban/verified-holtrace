"""Compare unmodified MONO_EXISTS in fresh processes on one pinned CPU."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile

sys.path.insert(0, "scripts")
from buckets import specialize

TRACE = Path("build/mono-exists.50")
REF = Path("build/holtrace-20261122/holtrace-verify")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def build(width):
    if width == 24:
        return Path("build/mono")
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        base = Path(tmp)
        for directory in ("src", "tests", "scripts", "proof", "benchmark"):
            shutil.copytree(directory, base / directory)
        shutil.copy("Makefile", base)
        specialize(base, width)
        subprocess.run(["make", "-j2", "build/mono"], check=True, cwd=base,
                       stdout=subprocess.DEVNULL)
        path = Path(f"build/mono-{width}")
        for suffix in ("", ".bin", ".classes"):
            shutil.copy(base / ("build/mono" + suffix), path.with_suffix(suffix))
        return path


def run(key, binary):
    with TRACE.open("rb") as f:
        p = subprocess.run(["build/measure", binary, "--latency"], stdin=f,
                           capture_output=True, check=True, timeout=10)
    expected = (b"verified 59336 bytes, 9465 lines, 46 types, 3953 terms, "
                b"2724 infs, 2724 thms, 0 typedefs\n" if key == "C" else b"accepted MONO_EXISTS\n")
    assert p.stdout == expected, p.stdout
    wall, minor, user, system, rss = p.stderr.split()
    return dict(wall_s=float(wall), minor_faults=int(minor), user_s=float(user),
                system_s=float(system), rss_kib=int(rss))


def measure():
    assert digest(TRACE) == "2b962f90cda08c8ad3d54ffd585199c260b8a7c1d1d4334884c1f0ae777605c2"
    bins = {"C": REF}
    data = {"C": dict(exe=digest(REF))}
    original = Path("build/mono.bin").read_bytes()
    signature = bytes.fromhex("48 c1 e8 28 4d 8d 04 c0")
    count = original.count(signature)
    assert count > 0
    for width in (24, 19, 14, 12):
        path = build(width)
        assert original.replace(signature, signature[:3] + bytes([64-width]) + signature[4:]) == \
            path.with_suffix(".bin").read_bytes()
        assert digest(path.with_suffix(".classes")) == digest(Path("build/mono.classes"))
        bins[str(width)] = path
        data[str(width)] = dict(exe=digest(path), code=digest(path.with_suffix(".bin")))
    cpu = int(os.environ.get("CPU", "18"))
    os.sched_setaffinity(0, {cpu})
    for key in bins:
        run(key, bins[key])
        data[key]["samples"] = []
    order = list(bins)
    for i in range(25):
        for key in order:
            data[key]["samples"].append(run(key, bins[key]))
        order = order[1:] + order[:1]
    for key, row in data.items():
        row["median"] = {k: statistics.median(r[k] for r in row["samples"])
                         for k in row["samples"][0]}
        row["peak_kib"] = max(r["rss_kib"] for r in row["samples"])
        row["speedup_vs_c"] = data["C"]["median"]["wall_s"] / row["median"]["wall_s"]
    return dict(input=TRACE.name, sha256=digest(TRACE), pins=digest(Path("tests/mono.tokens")),
                bytes=TRACE.stat().st_size, cpu=cpu, platform=platform.platform(),
                changed_shifts=count, timer="fork through wait4", runs=data)


if __name__ == "__main__":
    print(json.dumps(measure(), indent=2))
