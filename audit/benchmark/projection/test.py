"""Differential checks for sharing, shadowing, alpha conversion and set operations."""
import json
from pathlib import Path
import resource
import signal
import struct
import subprocess
import tempfile

resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
modes = ["naive", "memo", "skip", "both"]


def check(path, success=True):
    rows = []
    for mode in modes:
        p = subprocess.run(["build/project", mode, path], capture_output=True)
        if not success:
            assert p.returncode == -signal.SIGABRT and b"h[0] == ids[a]" in p.stderr, p
            continue
        p.check_returncode()
        rows.append(json.loads(p.stdout))
    if success:
        assert len({r["id_digest"] for r in rows}) == 1
        assert rows[0]["visits"] == rows[0]["naive_visits"]
        return rows


for name in ["eight", "pure", "collapse", "order", "prime"]:
    rows = check(Path("build") / (name + ".50.proj"))
    if name == "eight":
        assert rows[0]["deletes"] == 2 and rows[0]["checked_sets"] == 9

var, app, lam = (i << 30 for i in [1, 2, 3])
# Synthetic nodes isolate comparison. They need no typing or proof metadata.
nodes = [(var, 0), (var+1, 0), (var+2, 1),
         (lam, 0), (lam+1, 1), (lam+2, 2),  # identities at two types
         (lam, 3), (lam+1, 3), (lam+1, 0), (lam, 8),  # shadowing and capture
         (app, 1), (lam, 10), (lam+1, 10), (lam, 12), (app, 13)]
for _ in range(12):
    nodes.append((app+len(nodes)-1, len(nodes)-1))
nodes.append((lam, len(nodes)-1))
nodes.append((lam+2, len(nodes)-2))


def compare(path, i, j, same):
    # U's singleton set compares the two chosen projection IDs exactly.
    words = [ord("U"), i, 0, i, 1, j, 0, len(nodes), 1]
    words += [x for pair in nodes for x in pair]
    path.write_bytes(struct.pack(f"<{len(words)}I", *words))
    return check(path, same)


with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "terms"
    rows = compare(path, 3, 4, True)
    assert rows[-1]["hits"] > 0 and rows[-1]["skips"] > 0
    compare(path, 3, 5, False)
    compare(path, 6, 7, True)
    compare(path, 6, 9, False)
    compare(path, 11, 12, False)
print("Projection checks passed")
