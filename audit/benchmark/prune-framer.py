"""Prune a single exported theorem while retaining both subset laws."""
import hashlib
from pathlib import Path
import subprocess
import tempfile


source = Path("build/frame-identity.50")
pruner = Path("build/holtrace-20261122/holtrace-prune")
goal = "HT_FRAME_SUBROUTINE"
data = source.read_bytes()
if hashlib.sha256(data).hexdigest() != "54ec713fc1b97a26ba9a442e521e65786f89c4fbbae71076be4d5fa7352966f8":
    raise ValueError("unexpected proof")


def prune(raw, *names):
    return subprocess.check_output([pruner, *names], input=raw)


def operators(raw):
    return [s.split(b"]")[1] for s in raw.splitlines() if s.startswith(b"A")]


# First pass discovers the required subset declarations. The generic
# upstream pruner can omit the t after A or D. Both are required by the
# verified reader. Add temporary roots for those claims on a second pass.
first = prune(data, goal)
if hashlib.sha256(first).hexdigest() != "b8871ab7d42ab59984a09210e8894e668be86dee47e2fb66eee588200e5e9863":
    raise ValueError("unexpected first pruning")
Path("build/frame-first-prune.50").write_bytes(first)
used = operators(first)
keys = set(used)
roots = []
with tempfile.TemporaryFile(dir="build") as tagged:
    pending = None
    with source.open("rb") as f:
        for record in f:
            if record.startswith(b"A"):
                op = record.split(b"]")[1]
            if record.startswith((b"A", b"D")) and op in keys:
                if pending:
                    raise ValueError("expected subset law")
                pending = f"FRAME_LAW_{len(roots)}"
            tagged.write(record)
            if pending and record.startswith(b"t"):
                roots.append(pending)
                tagged.write(b"/!" + pending.encode() + b"\n")
                pending = None
    if pending or len(roots) != 2*len(used):
        raise ValueError("missing laws")
    tagged.seek(0)
    proof = subprocess.check_output([pruner, goal, *roots], stdin=tagged)
if operators(proof) != used:
    raise ValueError("changed operator numbering")
lines = proof.splitlines(keepends=True)
if [s[2:-1].decode() for s in lines if s.startswith(b"/!FRAME_LAW_")] != roots:
    raise ValueError("missing roots")
proof = b"".join(s for s in lines if not s.startswith(b"/!FRAME_LAW_"))
if not proof.endswith(b"/!HT_FRAME_SUBROUTINE\n"):
    raise ValueError("missing target")
Path("build/frame-laws.50").write_bytes(proof)
print(len(used), "subsets,", len(proof), "bytes,", hashlib.sha256(proof).hexdigest())
