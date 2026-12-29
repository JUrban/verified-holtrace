"""Sample the checker section on a whole accepted file or on a prefix
with a deliberate syntax error. Audit chains after sampling ends."""
from collections import Counter
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

cpu = int(os.environ.get("CPU", "17"))
os.sched_setaffinity(0, {cpu})
marker = sys.argv[3:] in (["--marker"], ["--checker"], ["--fused"])
refs = marker or sys.argv[3:] == ["--refs"]
near = refs or sys.argv[3:] == ["--near"]
if sys.argv[3:] and not near:
    raise ValueError("unexpected profiling mode")
full = sys.argv[2] == "full"
source = Path(sys.argv[1])
digest = hashlib.sha256()
cursor = [0, 0, 0]
size = 0


def count(data):
    global size
    digest.update(data)
    for i, ops in enumerate((b"ab", b"cdef", b"t")):
        # Each chunk starts at a record boundary. Its first opcode has
        # no preceding newline inside this chunk.
        cursor[i] += (data[0] in ops) + sum(data.count(b"\n"+bytes([op])) for op in ops)
    size += len(data)


def stream_counts(f, block):
    while chunk := f.read(block):
        count(chunk+f.readline() if not chunk.endswith(b"\n") else chunk)


with source.open("rb") as f:
    if full:
        stream_counts(f, 8 << 20)
    else:
        limit = int(sys.argv[2]) << 20
        raw = f.read(limit)
        assert len(raw) == limit
        data = raw[:raw.rindex(b"\n")+1]
        # Exercise many block boundaries even in the small smoke test.
        stream_counts(io.BytesIO(data), 65536)
        assert size == len(data) and digest.digest() == hashlib.sha256(data).digest()
code = Path("build/typed.bin").read_bytes()
assert code == Path("build/typed-profile.bin").read_bytes()
extra = {}
if near:
    image = Path("build/typed-profile.image").read_bytes()
    assert image[640:] == code
    extra["image"] = hashlib.sha256(image).hexdigest()
    expected = {
        "--near": "2c2026f327b537db4eab1a487537d02436e0038ac28487badec47331994ee4e8",
        "--refs": "44347f7a37566b3f1c4cca6981e698a4abd3aff4aa8066c1b963baac2a1677a2",
        "--fused": "9694458574115110f84344dc471459ce122374d9fe0c488f3e79721b0bf3b11f",
        "--checker": "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f",
        "--marker": "6bf2b259bdbb67d4ea9e40fe3e62d3db2975ca60a6789262456bdfbec835aee9",
    }
    assert extra["image"] == expected[sys.argv[3]]
parts = [Path(f) for f in Path("build/typed-parts.txt").read_text().splitlines()]
assert b"".join(p.read_bytes() for p in parts) == code
with tempfile.TemporaryDirectory(dir="build") as tmp:
    path = source if full else Path(tmp) / "prefix.50"
    if not full:
        path.write_bytes(data+b"\n")
    start = time.monotonic()
    p = subprocess.run(["build/typed-profile", "fermat", path], capture_output=True,
                       env=dict(os.environ, HT_STATS="1", HT_CHAINS="1"))
    wall = time.monotonic()-start
if full:
    assert p.returncode == 0 and p.stdout == b"accepted fermat statement with 26 declaration checks\n", p
else:
    assert p.returncode == 100 and not p.stdout, p
pools = {}
pc = Counter()
stats = {}
for line in p.stderr.decode().splitlines():
    if line.startswith("pool "):
        _, pool, *fields = line.split()
        buckets, entries, longest, misses, *hist = map(int, fields)
        assert sum(hist) == buckets and len(hist) == min(longest, 64)+1
        if longest <= 64:
            assert sum(i*c for i, c in enumerate(hist)) == entries
            assert sum(i*(i-1)//2*c for i, c in enumerate(hist)) == misses
        pools[pool] = dict(buckets=buckets, entries=entries, longest=longest,
                           insertion_misses=misses, lengths_64plus=hist)
    elif "=" in line:
        for field in line.split():
            k, v = field.split("=")
            stats[k] = int(v)
    else:
        off, hits = line.split()
        if off == "outside":
            stats[off] = int(hits)
        else:
            pc[int(off)] += int(hits)
assert set(pools) == {"names", "types", "terms", "projection", "labels"}
for pool, key in zip(("names", "types", "terms", "projection"), ("names", "types", "nodes", "projected")):
    direct = stats["direct_15" if marker else "direct_31"] if near and pool == "projection" else 0
    assert pools[pool]["entries"] + direct == stats[key]
    if near:
        assert stats[pool+"_repeated_bit"] <= pools[pool]["entries"]
assert sum(stats[k] for k in ("plain", "bound_only", "lambda_only", "both")) == stats["projected"]
assert sum(stats[k] for k in ("plain_vars", "plain_primitives", "plain_apps")) == stats["plain"]
if near:
    extra["direct_by_bit"] = [stats.pop(f"direct_{bit}") for bit in range(32)]
    assert all(0 <= n <= stats["plain"] for n in extra["direct_by_bit"])
    assert extra["direct_by_bit"][31] == stats["plain_mask31_clear"]
assert stats["plain_mask31_clear"] <= stats["plain"] <= stats["cache"] <= stats["nodes"]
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


if near:
    extra["locality_binder"] = samples_in("build/near.bin")
    assert code.count(Path("build/near.bin").read_bytes()) == 3
    assert code.count(Path("build/bindcode.bin").read_bytes()) == 14
print(json.dumps(dict(**extra, cpu=cpu, size=size, sha256=digest.hexdigest(), full=full,
                      code=hashlib.sha256(code).hexdigest(), wall_including_audit_s=wall, pools=pools,
                      stats=stats, total=sum(pc.values()), binder=samples_in("build/bindcode.bin"),
                      chains=None if near else samples_in("build/fastcode.bin"), parts=groups.most_common(),
                      histogram=pc.most_common()), indent=2))
