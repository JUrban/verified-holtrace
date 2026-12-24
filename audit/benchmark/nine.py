"""Fresh single-core runs of the linked S and S/T drivers against upstream C."""
import json
import os
from pathlib import Path
import platform
import subprocess

from eight import EXES, compare, digest, index


def body(name):
    header, data = Path("tests", name + ".50").read_bytes().split(b"\n", 1)
    assert header == b"HOLTrace 1"
    return data


def generate(case, copies, driver="nine"):
    path = Path("build", case + "-" + driver + ".50")
    src = body({"capture": "scapture-rel", "tcapture": "tcapture-rel"}.get(case, "nine"))
    terms = sum(line[:1] in (b"c", b"d", b"e", b"f") for line in src.splitlines())
    with path.open("wb") as out:
        out.write(b"HOLTrace 1\n")
        if case == "tcapture":
            # Share the eight types. Terms and theorems use relative indices.
            first = src.index(b"c4=")
            out.write(src[:first])
            for _ in range(copies):
                out.write(src[first:])
            out.write(body("eight").replace(b"1", index(terms * copies + 1)))
        elif case == "capture":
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
    opcode = b"T" if case == "tcapture" else b"S"
    assert sum(line.startswith(opcode) for line in data) == copies
    return path, claims, sum(line[:1] in (b"c", b"d", b"e", b"f") for line in data)


def measure(case, count, driver="nine"):
    programs = {driver: "build/" + driver, "reference": EXES["reference"]}
    return compare(programs, driver, case, count, *generate(case, count, driver))


def run(driver):
    programs = {driver: "build/" + driver, "reference": EXES["reference"]}
    cases = [("shared", 80000), ("distinct", 80000), ("capture", 160000)]
    if driver == "ten":
        cases.append(("tcapture", 160000))
    cpu = int(os.environ.get("CPU", "18"))
    os.sched_setaffinity(0, {cpu})
    print(json.dumps(dict(
        cpu=cpu, model=next(s.split(":", 1)[1].strip() for s in
                            Path("/proc/cpuinfo").read_text().splitlines() if s.startswith("model name")),
        platform=platform.platform(), gcc=subprocess.check_output(
            ["gcc", "--version"], text=True).splitlines()[0],
        sha256={path: digest(path) for path in [*programs.values(), f"build/{driver}.bin",
                                                f"build/{driver}.classes", "build/measure"]},
        inputs=[measure(case, count, driver) for case, count in cases]), indent=2))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", choices=["nine", "ten"], default="nine")
    run(parser.parse_args().driver)
