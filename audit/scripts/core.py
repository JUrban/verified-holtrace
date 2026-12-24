"""Reproduce early library targets from pinned input bytes."""
from collections import Counter
import hashlib
from pathlib import Path
import subprocess
import sys


def cut(source, stop, out, digest, counts):
    data = bytearray()
    ops = Counter()
    with Path(source).open("rb") as f:
        for line in f:
            if line.startswith(b"X") and "X" not in counts:
                break
            data.extend(line)
            ops[chr(line[0])] += 1
            if line == stop or isinstance(stop, int) and ops["t"] == stop:
                break
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{source} has the wrong prefix")
    if any(ops[op] != n for op, n in counts.items()) or any(ops[op] for op in "AD") or ops["X"] != counts.get("X", 0):
        raise ValueError(ops)
    if isinstance(stop, bytes) and not data.endswith(stop):
        raise ValueError("missing final export")
    print(out, digest, len(data), dict(sorted(ops.items())), flush=True)
    subprocess.run(["build/holtrace-20261122/holtrace-verify"], input=data, check=True)
    Path(out).write_bytes(data)


if __name__ == "__main__":
    cut("build/prime.50", b"/!MONO_EXISTS\n", "build/mono-exists.50",
        "2b962f90cda08c8ad3d54ffd585199c260b8a7c1d1d4334884c1f0ae777605c2",
        {"C": 9, "/": 17, "S": 980, "T": 14, "t": 2724})
    cut("build/prime.50", b"/!EXCLUDED_MIDDLE\n", "build/excluded-middle.50",
        "be6e398d2d6d4247ff6db4cd0c6e3e3d94f4747310c10c6b6f61528ef9f6c402",
        {"C": 9, "/": 21, "S": 1229, "T": 21, "t": 3666, "X": 2})
    cut("build/prime.50", b"/!PAIR_EXISTS_THM\n", "build/pair-exists.50",
        "fe2cc136ce76388eee3058e81e2acae9184dbb9b181ae4191ec872db8b0ec9d2",
        {"C": 12, "/": 30, "S": 2610, "T": 89, "t": 9963, "X": 2})
    if sys.argv[1:] == ["--fermat"]:
        cut("build/flt/run/seg.0001.50", None, "build/ferm-pre-x.50",
            "fb637fe02adb187ad34142c9cd9be40f92a3be680cbd0d201343b540fe03e0cf",
            {"C": 10, "/": 0, "S": 2919, "T": 25, "t": 9640})
        cut("build/flt/run/seg.0001.50", 9379, "build/exists-unique.50",
            "b19166ed5bfa4274051b1cb96a455833716f5c38c528d3d1014282f7b7e21160",
            {"C": 10, "/": 0, "S": 2843, "T": 22, "t": 9379})
    elif sys.argv[1:]:
        raise SystemExit("usage: python3 scripts/core.py [--fermat]")
