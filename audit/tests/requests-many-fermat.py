#!/usr/bin/env python3
"""Find the last and an early theorem in the unmodified public proof."""
from hashlib import file_digest, sha256
from pathlib import Path
import os
import struct
import subprocess
import sys
import tempfile

os.chdir(Path(__file__).resolve().parents[1])
proof = Path("build/fermat-sparse.50")
with proof.open("rb") as f:
    if file_digest(f,"sha256").hexdigest() != (
            "edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac"):
        raise SystemExit("expected the published fermat-sparse-v1 file")
with tempfile.TemporaryDirectory(dir="build") as directory:
    goals, hints = [Path(directory)/x for x in ["two.50","answers"]]
    goals.write_bytes(Path("tests/fermat-goals.50").read_bytes() + b"b0bool\nc!T\nX!\nt!\n")
    target = {"--arena": "build/requests-arena", "--legacy": "build/holtrace-goals-legacy", "--goals": "build/holtrace-goals",
              "--intro": "build/holtrace-goals-intro"}
    exe = target[sys.argv[1]] if sys.argv[1:] else "build/requests-many"
    args = [exe,"--expect","2","--huge-pages"]

    def run(option, result):
        p = subprocess.run([*args, option, hints, goals, proof], capture_output=True)
        if p.returncode != result or p.stdout != (b"" if result else b"accepted 2 requests\n"):
            raise AssertionError(p)
        print(option, result, (p.stdout or p.stderr).strip().decode(), flush=True)

    run("--save-hints",0)
    data = hints.read_bytes()
    size, = struct.unpack_from("<Q",data,16)
    appendix = data[-size:]
    numbers = [int(x[1:],32)+1 for x in appendix.splitlines() if x.startswith(b"S")]
    assert numbers == [52629112,20], numbers
    print("appendix",size,sha256(appendix).hexdigest(),"claims",numbers,flush=True)
    run("--hints",0)
    goals.write_bytes(goals.read_bytes().replace(b"b0bool\nc!T\nX!\nt!\n",b"b0bool\nc!F\nX!\nt!\n"))
    run("--hints",100)
