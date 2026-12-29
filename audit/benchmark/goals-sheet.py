#!/usr/bin/env python3
"""Compare the default streaming checker with the intro engine or audit snapshot."""
import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--rounds", type=int, default=4, help="alternating pairs per input")
parser.add_argument("--fermat", action="store_true", help="include the published sparse proof")
parser.add_argument("--v1", type=Path, help="use holtrace-goals-v1 as the comparison build")
args = parser.parse_args()
programs = {"intro": Path("build/holtrace-goals-intro"), "default": Path("build/holtrace-goals")}
if args.v1:
    programs = {"v1": args.v1, "default": programs["default"]}
result = {"cpu": sorted(os.sched_getaffinity(0)),
          "executables": {k: digest(v) for k, v in programs.items()}, "cases": {}}


def compare(label, goals, proof, count, options):
    rows = []
    info = result["cases"][label] = {
        "goals": digest(goals), "proof": digest(proof), "bytes": proof.stat().st_size,
        "requests": count, "options": options, "runs": rows,
    }
    hints = Path(directory)/label
    # Price proposal separately. All repeated calls use identical saved
    # hints and still check the original files from the start.
    for i in range(args.rounds+1):
        for version in (programs if i == 0 or i % 2 else reversed(programs)):
            path = hints if i or version != "default" else hints.with_suffix(".default")
            flags = ["--save-hints" if i == 0 else "--hints", path]
            cmd = [programs[version], "--stream", "--expect", str(count), *options, *flags, goals, proof]
            start = time.perf_counter()
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE)
            _, status, usage = os.wait4(p.pid, 0)
            seconds = time.perf_counter() - start
            p.returncode = os.waitstatus_to_exitcode(status)
            out, _ = p.communicate()
            if p.returncode or out != f"accepted {count} requests\n".encode():
                raise RuntimeError((cmd, p.returncode, out))
            if info.setdefault("hints", digest(path)) != digest(path):
                raise ValueError("the two proposals differ")
            rows.append(dict(version=version, pair=i, search=i == 0, seconds=round(seconds, 4),
                             rss_kib=usage.ru_maxrss))


with tempfile.TemporaryDirectory(dir="build") as directory:
    compare("reals", Path("tests/real-requests.50"), Path("build/hol_lib.50"), 4, [])
    if args.fermat:
        two = Path(directory)/"two.50"
        two.write_bytes(Path("tests/fermat-goals.50").read_bytes()+b"b0bool\nc!T\nX!\nt!\n")
        compare("fermat", two, Path("build/fermat-sparse.50"), 2, ["--huge-pages"])
print(json.dumps(result, indent=2))
