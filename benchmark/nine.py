"""Fresh single-core runs of the linked S driver against upstream C."""
import json
import os
from pathlib import Path
import platform
import subprocess

from eight import EXES, compare, digest, index

PROGRAMS = {"nine": "build/nine", "reference": EXES["reference"]}


def body(name):
    header, data = Path("tests", name + ".50").read_bytes().split(b"\n", 1)
    assert header == b"HOLTrace 1"
    return data


def generate(case, copies):
    path = Path("build", case + "-nine.50")
    src = body("scapture-rel" if case == "capture" else "nine")
    terms = sum(line[:1] in (b"c", b"d", b"e", b"f") for line in src.splitlines())
    with path.open("wb") as out:
        out.write(b"HOLTrace 1\n")
        if case == "capture":
            # The only absolute reference in this block is type zero (bool).
            for _ in range(copies):
                out.write(src)
            out.write(body("eight").replace(b"1", index(terms * copies + 1)))
        else:
            for i in range(copies):
                # Term zero (equality) stays the same. Relocate the U and t
                # references to p. Only the last p has to match the goal.
                var = b"p" if case == "shared" or i == copies - 1 else b"v" + index(i)
                out.write(src.replace(b"d#p", b"d#" + var).replace(b"4", index(terms * i + 4)))
    data = path.read_bytes().splitlines()
    claims = sum(line.startswith(b"t") for line in data)
    assert sum(line.startswith(b"S") for line in data) == copies
    return path, claims, sum(line[:1] in (b"c", b"d", b"e", b"f") for line in data)


def measure(case, count):
    return compare(PROGRAMS, "nine", case, count, *generate(case, count))


if __name__ == "__main__":
    cpu = int(os.environ.get("CPU", "18"))
    os.sched_setaffinity(0, {cpu})
    print(json.dumps(dict(
        cpu=cpu, model=next(s.split(":", 1)[1].strip() for s in
                            Path("/proc/cpuinfo").read_text().splitlines() if s.startswith("model name")),
        platform=platform.platform(), gcc=subprocess.check_output(
            ["gcc", "--version"], text=True).splitlines()[0],
        sha256={path: digest(path) for path in [*PROGRAMS.values(), "build/nine.bin",
                                                "build/nine.classes", "build/measure"]},
        inputs=[measure("shared", 80000), measure("distinct", 80000),
                measure("capture", 160000)]), indent=2))
