"""Matched fresh-process comparison on generated, accepted HOLTrace inputs."""
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import time

EXES = {"eight": "build/eight", "reference": "build/holtrace-20261122/holtrace-verify"}
GOAL = b"accepted |- (\\p:bool. p) p = p\n"


def digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def index(n):
    digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUV"
    out = b""
    while n:
        n, digit = divmod(n, 32)
        out = bytes([digits[digit]]) + out
    return out or b"0"


def generate(case, count):
    name = "abs" if case == "nonempty" else "eight"
    header, body = Path("tests", name + ".50").read_bytes().split(b"\n", 1)
    target = Path("build", case + "-eight.50")
    lines = body.splitlines()
    terms = sum(line[:1] in (b"c", b"d", b"e", b"f") for line in lines)
    claims = sum(line.startswith(b"t") for line in lines)
    with target.open("wb") as f:
        f.write(header + b"\n")
        for i in range(count):
            if case == "nonempty":
                f.write(body)
            else:
                # The last block must still derive the exact fixed goal.
                var = b"p" if case == "shared" or i == count - 1 else b"x" + index(i)
                f.write(body.replace(b"d#p", b"d#" + var).replace(b"1", index(terms * i + 1)))
    return target, claims * count, terms * count


def sample(key, path, claims, terms, exes):
    with path.open("rb") as f:
        start = time.monotonic_ns()
        child = subprocess.run(["build/measure", exes[key]], stdin=f,
                               capture_output=True, check=True, timeout=30)
        wall = (time.monotonic_ns() - start) / 1e9
    if key != "reference":
        assert child.stdout == GOAL
    else:
        assert child.stdout.startswith(f"verified {path.stat().st_size} bytes,".encode())
        assert f"{terms} terms, {claims} infs, {claims} thms,".encode() in child.stdout
    user, sys, rss = child.stderr.split()
    return child.stdout.decode().strip(), dict(wall_s=wall, user_s=float(user),
                                              sys_s=float(sys), rss_kib=int(rss))


def measure(case, count):
    path, claims, terms = generate(case, count)
    return compare(EXES, "eight", case, count, path, claims, terms)


def compare(exes, driver, case, count, path, claims, terms):
    result = dict(case=case, copies=count, input=path.name, bytes=path.stat().st_size,
                  sha256=digest(path), claims=claims, term_slots=terms)
    assert 0 < result["bytes"] <= 1 << (24 if driver == "eight" else 30)
    for key in exes:
        result[key] = dict(samples=[])
    for run in range(5):
        for key in (list(exes) if run % 2 == 0 else list(reversed(exes))):
            verdict, row = sample(key, path, claims, terms, exes)
            assert result[key].setdefault("verdict", verdict) == verdict
            result[key]["samples"].append(row)
    for key in exes:
        rows = result[key]["samples"]
        result[key]["median_s"] = statistics.median(r["wall_s"] for r in rows)
        result[key]["peak_kib"] = max(r["rss_kib"] for r in rows)
    result["reference_over_" + driver] = result["reference"]["median_s"] / result[driver]["median_s"]
    return result


if __name__ == "__main__":
    cpu = int(os.environ.get("CPU", "18"))
    os.sched_setaffinity(0, {cpu})
    print(json.dumps(dict(
        cpu=cpu, model=next(s.split(":", 1)[1].strip() for s in
                            Path("/proc/cpuinfo").read_text().splitlines() if s.startswith("model name")),
        platform=platform.platform(), gcc=subprocess.check_output(
            ["gcc", "--version"], text=True).splitlines()[0],
        sha256={path: digest(path) for path in [*EXES.values(), "build/eight.bin",
                                                "build/eightclasses.bin", "build/measure"]},
        inputs=[measure("shared", 80000), measure("distinct", 80000),
                measure("nonempty", 80000)]), indent=2))
