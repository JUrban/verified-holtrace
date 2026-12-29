"""Differential replay at the actual linked entry, Linux/x86-64."""
from pathlib import Path
import os
import random
import resource
import subprocess
import sys
import tempfile


proof = Path("tests/box.50").read_bytes()
last = proof.index(b"/!BOX_REP")
verdict = b"accepted box statement in trace context\n"
programs = ["build/typed-"+name for name in ("near-base", "scan-base", "late-base", "refs-base", "marker-base", "quartet-base")]
programs.append("build/verified-holtrace")
if sys.argv[1:] == ["--fused"]:
    programs = ["build/verified-holtrace", "build/checker-fused"]
elif len(sys.argv)>1:
    raise SystemExit("use [--fused]")
os.environ.pop("HT_STATS", None)


def cases():
    # The last export is optional. No earlier prefix has the target.
    for i in range(len(proof)+1):
        yield proof[:i], i in (last, len(proof))
    # Every byte in the opcode position at an application, a pending
    # subset law and an ordinary claim. Some mutations are still legal.
    for marker in (b"\ne0!#", b"\nt!\nD!", b"\nt!\nA"):
        i = proof.index(marker)+1
        for op in range(256):
            yield proof[:i]+bytes([op])+proof[i+1:], None
    # Long printable records and control bytes at page boundaries.
    for size in (4095, 4096, 4097, 8191, 8192, 8193):
        data = proof[:last]+b"/!"+b"Z"*(size-last-3)
        yield data+b"\n", True
        for byte in (b"\r", b"\x7f", b"\x00", b"\xff"):
            yield data+byte+b"\n", False
    rng = random.Random(1837)
    for _ in range(1024):
        i = rng.randrange(len(proof))
        n = rng.randrange(0, 9)
        b = rng.choice([b"", b"\n", b"\nC", b"\nA", b"e", b"t", b"V"*32, rng.randbytes(n)])
        yield proof[:i]+b+proof[i+rng.randrange(5):], None


def run(program, path):
    p = subprocess.run([program, "box", path], timeout=3, capture_output=True)
    if p.stderr or (p.returncode, p.stdout) not in ((0, verdict), (100, b"")):
        raise RuntimeError(program, p, path.stat().st_size)
    return p.returncode == 0


def limit(kib):
    size = kib*1024
    resource.setrlimit(resource.RLIMIT_AS, (size, size))


# The linked 28-bit executables reserve 10 GiB of sparse bucket mappings.
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
limit(32 << 20)
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)/"candidate.50"
    accepted = 0
    for count, (data, expected) in enumerate(cases(), 1):
        path.write_bytes(data)
        results = [run(program, path) for program in programs]
        if len(set(results)) != 1 or (expected is not None and results[0] != expected):
            raise RuntimeError(count, results, expected, len(data))
        accepted += int(results[0])
    path.write_bytes(proof)
    limit(256 << 10)
    for program in programs:
        p = subprocess.run([program, "box", path], timeout=3, capture_output=True)
        if p.returncode != 111 or p.stdout:
            raise RuntimeError("expected allocation failure", program, p)
print(f"PASS: {len(programs)} linked checkers agree on {count} cases ({accepted} acceptances) and fail closed on OOM")
