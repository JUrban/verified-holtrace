#!/usr/bin/env python3
"""Full-size raw goals tests. Requires the published fermat-sparse-v1 file."""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
os.chdir(root)
goals = Path("tests/fermat-goals.50")
proof = Path("build/fermat-sparse.50")
with proof.open("rb") as f:
    if hashlib.file_digest(f, "sha256").hexdigest() != (
            "edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac"):
        raise SystemExit("expected the published fermat-sparse-v1 proof")


def run(name, spec, trace, count=None, reason=b""):
    result = subprocess.run(["build/requests-stream", "--hints", "build/fermat.hints",
                             spec, trace], capture_output=True)
    verdict = (100, b"") if count is None else (0, f"accepted {count} requests\n".encode())
    if (result.returncode, result.stdout) != verdict or reason not in result.stderr:
        raise AssertionError((name, result))
    print(name, result.returncode, (result.stdout or result.stderr).decode().strip(), flush=True)


run("original", goals, proof, 1)
with tempfile.TemporaryDirectory(dir="build") as directory:
    other = Path(directory) / "goals.50"
    # A label does not change the term table. Request its last term again.
    other.write_bytes(goals.read_bytes() + b"X!\nt!\n")
    run("same request twice", other, proof, 2)
    # Add a new request for falsity, keeping the hints and proof unchanged.
    other.write_bytes(goals.read_bytes() + b"b0bool\nc!F\nX!\nt!\n")
    run("additional request for F", other, proof, reason=b"before the first proof claim")

    # Keep the original file intact even if it is hard-linked to another run.
    damaged = Path(directory) / "proof.50"
    subprocess.run(["cp", "--reflink=auto", proof, damaged], check=True)
    end = b"t@\n/!FERMAT_LAST_THEOREM\n"
    with damaged.open("r+b") as f:
        f.seek(-len(end), os.SEEK_END)
        if f.read() != end:
            raise AssertionError("unexpected last theorem")
        # Add a hypothesis to the final, hypothesis-free theorem.
        f.seek(-len(end), os.SEEK_END)
        f.write(b"t@" + end[1:])
    run("changed last claim", goals, damaged, reason=b"rejected after 52629112 claims")
