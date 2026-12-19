"""Check the smallest pruned prefix containing the whole fixed plan."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile


binary = sys.argv[1] if len(sys.argv) > 1 else "build/typed"


def check(path, left):
    p = subprocess.run([binary, "anchors", path], capture_output=True,
                       env={**os.environ, "HT_STATS": "1"}, timeout=20)
    if left == 0:
        assert (p.returncode, p.stdout, p.stderr) == (
            0, b"accepted anchors statement with 26 declaration checks\n", b""), p
        return
    assert p.returncode == 100 and not p.stdout, p
    # The altered file still reaches the final <= claim with an exhausted
    # manifest. The earlier equations and laws are checked separately.
    assert p.stderr.startswith(f"required={left}\n".encode()), p
    assert p.stderr.endswith(b"claims=32667 pending=0 fresh=0 ops=4 remaining=0\n"), p


with open("build/fermat-pruned.50", "rb") as source:
    data = source.read(812942)
assert sha256(data).hexdigest() == "1b87ef0ac24271d097cf5b7be5829a09741b27e0c045bf08c1689faaace2fb8a"
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "prefix.50"
    path.write_bytes(data)
    check(path, 0)
    for old, new, left in [(b"ABS_prod", b"ABX_prod", 17), (b"mk_num", b"my_num", 10),
                           (b"BIT0", b"BIX0", 6), (b"EXP", b"EXQ", 2)]:
        path.write_bytes(data.replace(old, new))
        check(path, left)
print("PASS: 26 required declarations and four coherent renamings with the same final claim")
