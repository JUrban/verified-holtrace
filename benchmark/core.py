"""Compare unmodified library prefixes in fresh processes on one pinned CPU."""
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

if sys.argv[1:] == ["--prex"]:
    DRIVER = "prex"
    TRACE = Path("build/ferm-pre-x.50")
    TRACE_HASH = "fb637fe02adb187ad34142c9cd9be40f92a3be680cbd0d201343b540fe03e0cf"
    C_REPORT = (b"verified 194232 bytes, 31324 lines, 60 types, 11983 terms, "
                b"9640 infs, 9640 thms, 0 typedefs\n")
    REPORT = b"accepted pre-X goal\n"
elif sys.argv[1:] == ["--exists-unique"]:
    DRIVER = "exists-unique"
    TRACE = Path("build/exists-unique.50")
    TRACE_HASH = "b19166ed5bfa4274051b1cb96a455833716f5c38c528d3d1014282f7b7e21160"
    C_REPORT = (b"verified 188709 bytes, 30425 lines, 59 types, 11607 terms, "
                b"9379 infs, 9379 thms, 0 typedefs\n")
    REPORT = b"accepted EXISTS_UNIQUE\n"
elif sys.argv[1:] == ["--excluded-middle"]:
    DRIVER = "excluded-middle"
    TRACE = Path("build/excluded-middle.50")
    TRACE_HASH = "be6e398d2d6d4247ff6db4cd0c6e3e3d94f4747310c10c6b6f61528ef9f6c402"
    C_REPORT = (b"verified 80125 bytes, 12884 lines, 52 types, 5478 terms, "
                b"3666 infs, 3666 thms, 0 typedefs\n")
    REPORT = b"accepted EXCLUDED_MIDDLE\n"
elif sys.argv[1:] == ["--pair-exists"]:
    DRIVER = "pair-exists"
    TRACE = Path("build/pair-exists.50")
    TRACE_HASH = "fe2cc136ce76388eee3058e81e2acae9184dbb9b181ae4191ec872db8b0ec9d2"
    C_REPORT = (b"verified 243033 bytes, 38771 lines, 134 types, 18680 terms, "
                b"9963 infs, 9963 thms, 0 typedefs\n")
    REPORT = b"accepted PAIR_EXISTS_THM\n"
elif sys.argv[1:] in ([], ["--basis"]):
    DRIVER = "basis" if sys.argv[1:] else "mono"
    TRACE = Path("build/mono-exists.50")
    TRACE_HASH = "2b962f90cda08c8ad3d54ffd585199c260b8a7c1d1d4334884c1f0ae777605c2"
    C_REPORT = (b"verified 59336 bytes, 9465 lines, 46 types, 3953 terms, "
                b"2724 infs, 2724 thms, 0 typedefs\n")
    REPORT = b"accepted MONO_EXISTS\n"
else:
    raise SystemExit("usage: python3 benchmark/core.py [--basis|--prex|--exists-unique|--excluded-middle|--pair-exists]")

REF = Path("build/holtrace-20261122/holtrace-verify")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def build(width):
    if width == "adaptive":
        return Path("build", DRIVER)
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        base = Path(tmp)
        for directory in ("src", "tests", "scripts", "proof", "benchmark"):
            shutil.copytree(directory, base / directory)
        shutil.copy("Makefile", base)
        specialize(base, width)
        subprocess.run(["make", "-j2", f"build/{DRIVER}"], check=True, cwd=base,
                       stdout=subprocess.DEVNULL)
        path = Path(f"build/{DRIVER}-{width}")
        for suffix in ("", ".bin", ".classes"):
            shutil.copy(base / (f"build/{DRIVER}" + suffix), path.with_suffix(suffix))
        return path


def run(key, binary):
    with TRACE.open("rb") as f:
        p = subprocess.run(["build/measure", binary, "--latency"], stdin=f,
                           capture_output=True, check=True, timeout=10)
    expected = C_REPORT if key == "C" else REPORT
    assert p.stdout == expected, p.stdout
    wall, minor, user, system, rss = p.stderr.split()
    return dict(wall_s=float(wall), minor_faults=int(minor), user_s=float(user),
                system_s=float(system), rss_kib=int(rss))


def measure():
    assert digest(TRACE) == TRACE_HASH
    bins = {"C": REF}
    data = {"C": dict(exe=digest(REF))}
    original = Path("build/mono.bin").read_bytes()
    for width in ("adaptive", 24, 19, 14, 12):
        path = build(width)
        assert original == path.with_suffix(".bin").read_bytes()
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
    fixture = "mono" if DRIVER == "basis" else DRIVER
    pins = Path(f"tests/{fixture}.tokens").read_bytes()
    if DRIVER == "basis":
        pins = b"".join(pins.splitlines(keepends=True)[:16])
    policy = (dict(axiom_vectors=digest(Path("tests/classical.tokens")))
              if DRIVER in ("excluded-middle", "pair-exists") else {})
    return dict(input=TRACE.name, sha256=digest(TRACE), pins=sha256(pins).hexdigest(),
                driver=DRIVER, pinned_equations=sum(bool(x) for x in pins.splitlines()[2::3]), **policy,
                bytes=TRACE.stat().st_size, cpu=cpu, platform=platform.platform(),
                adaptive_bits=max(12, min(24, TRACE.stat().st_size.bit_length()-4)), timer="fork through wait4", runs=data)


if __name__ == "__main__":
    print(json.dumps(measure(), indent=2))
