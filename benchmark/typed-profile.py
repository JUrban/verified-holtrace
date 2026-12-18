"""Sample the exact checker section on a bounded prefix, followed by a
deliberate syntax error. Check cursors to detect any premature failure."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

cpu = int(os.environ.get("CPU", "17"))
os.sched_setaffinity(0, {cpu})
size = int(sys.argv[2]) << 20
with Path(sys.argv[1]).open("rb") as f:
    data = f.read(size)
assert len(data) == size
data = data[:data.rindex(b"\n")+1]
cursor = [sum(data.count(b"\n"+bytes([op])) for op in ops) for ops in (b"ab", b"cdef", b"t")]
code = Path("build/typed.bin").read_bytes()
assert code == Path("build/typed-profile.bin").read_bytes()
parts = [Path(f) for f in Path("build/typed-parts.txt").read_text().splitlines()]
assert b"".join(p.read_bytes() for p in parts) == code
with tempfile.TemporaryDirectory(dir="build") as tmp:
    path = Path(tmp) / "prefix.50"
    path.write_bytes(data+b"\n")
    start = time.monotonic()
    p = subprocess.run(["build/typed-profile", "fermat", path], capture_output=True,
                       env=dict(os.environ, HT_STATS="1"))
    wall = time.monotonic()-start
assert p.returncode == 100 and not p.stdout, (p.returncode, p.stdout)
pc = Counter()
stats = {}
for line in p.stderr.decode().splitlines():
    if "=" in line:
        for field in line.split():
            k, v = field.split("=")
            stats[k] = int(v)
    else:
        off, hits = line.split()
        if off == "outside":
            stats[off] = int(hits)
        else:
            pc[int(off)] += int(hits)
actual = [stats[k] for k in ("tys", "terms", "claims")]
assert actual == cursor, (actual, cursor)
base = 0
groups = Counter()
for part in parts:
    top = base + part.stat().st_size
    groups[part.stem] += sum(n for i, n in pc.items() if base <= i < top)
    base = top


def samples_in(needle):
    pattern = Path(needle).read_bytes()
    hits = offset = 0
    while (pos := code.find(pattern, offset)) >= 0:
        offset = pos+len(pattern)
        hits += sum(n for i, n in pc.items() if pos <= i < offset)
    return hits


print(json.dumps(dict(cpu=cpu, size=len(data), sha256=hashlib.sha256(data).hexdigest(),
                      code=hashlib.sha256(code).hexdigest(), sampled_wall_s=wall,
                      stats=stats, total=sum(pc.values()), binder=samples_in("build/bindcode.bin"),
                      chains=samples_in("build/fastcode.bin"), parts=groups.most_common(),
                      histogram=pc.most_common()), indent=2))
