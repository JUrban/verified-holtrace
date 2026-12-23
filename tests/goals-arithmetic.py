#!/usr/bin/env python3
"""Check the eight independent requests, then misdirect just one witness."""
from hashlib import file_digest, sha256
from pathlib import Path
import os
import subprocess
import tempfile

os.chdir(Path(__file__).resolve().parents[1])
proof = Path("build/fermat-sparse.50")
goals = Path("tests/fermat-arithmetic.50")
with proof.open("rb") as f:
    if file_digest(f, "sha256").hexdigest() != (
            "edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac"):
        raise SystemExit("expected the published fermat-sparse-v1 file")
labels = [s[2:].decode() for s in goals.read_bytes().splitlines() if s.startswith(b"/!REQUEST_")]
assert len(labels) == 8
args = ["build/holtrace-goals", "--expect", "8"]


def check(option, path, status):
    p = subprocess.run([*args, option, path, goals, proof], capture_output=True)
    expected = b"" if status else b"accepted 8 requests\n"
    if (p.returncode, p.stdout) != (status, expected):
        raise AssertionError(p)
    if status and b"proof or appendix rejected after 52629114 claims" not in p.stderr:
        raise AssertionError(("expected rejection on the second witness", p))
    print(option, status, (p.stdout or p.stderr).strip().decode(), flush=True)


with tempfile.TemporaryDirectory(dir="build") as directory:
    hints = Path(directory)/"answers"
    check("--save-hints", hints, 0)
    data = hints.read_bytes()
    assert data[:8] == b"HTECHO01"
    size = int.from_bytes(data[16:24], "little")
    appendix = data[-size:]
    print("appendix", size, sha256(appendix).hexdigest())
    rows = [s for s in appendix.splitlines() if s.startswith(b"S")]
    claims = [1+int(row[1:], 32) for row in rows]
    assert claims == [824604, 16283, 16185, 18286, 18073, 14865, 14783, 52629112]
    for label, number in zip(labels, claims):
        print(label, number)
    check("--hints", hints, 0)
    # Both absolute references denote real theorems in the file. The
    # statement of distributivity cannot justify associativity.
    assert labels[1:3] == ["REQUEST_MULT_ASSOC", "REQUEST_DISTRIB"]
    wrong = appendix.replace(b"\n"+rows[1]+b"\n", b"\n"+rows[2]+b"\n", 1)
    assert wrong != appendix and len(wrong) == size
    hints.write_bytes(data[:-size]+wrong)
    print("replace claim", claims[1], "with", claims[2], flush=True)
    check("--hints", hints, 100)
