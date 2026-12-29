"""Cold local files on Linux. Only advise a private, freshly written copy."""
import argparse
import ctypes
import json
import mmap
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

from run import check_reference, digest, machine, run


def residency(f):
    n = os.fstat(f.fileno()).st_size
    pages = (n + mmap.PAGESIZE-1)//mmap.PAGESIZE
    vec = (ctypes.c_ubyte * pages)()
    # This writable, private mapping provides an address without faulting
    # the contents in. Query the kernel before opening the timed process.
    with mmap.mmap(f.fileno(), n, access=mmap.ACCESS_COPY) as m:
        addr = ctypes.addressof(ctypes.c_ubyte.from_buffer(m))
        rc = ctypes.CDLL(None, use_errno=True).mincore(ctypes.c_void_p(addr), ctypes.c_size_t(n), vec)
        if rc:
            raise OSError(ctypes.get_errno(), "mincore")
    return dict(pages=pages, resident=sum(b & 1 for b in vec))


def evict(path):
    with path.open("rb") as f:
        for i in range(10):
            os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
            sample = residency(f)
            if sample["resident"] == 0:
                return sample
            time.sleep(.15)
    raise RuntimeError("could not start with an empty file cache", sample)


def decompress(src, path):
    with src.open("rb") as f:
        p = subprocess.run(["build/measure", zstd, "--latency", "--single-thread",
                            "--no-asyncio", "-dq", "-o", path], stdin=f,
                           capture_output=True, check=True)
    if p.stdout:
        raise RuntimeError(p.stdout)
    wall, minor, user, system, rss = p.stderr.split()
    return dict(wall_s=float(wall), user_s=float(user), sys_s=float(system),
                rss_kib=int(rss), minor_faults=int(minor))


def trial(program, sample, out, compressed):
    if compressed:
        out.unlink(missing_ok=True)
    state = evict(sample)
    begin = time.monotonic_ns()
    dec = decompress(sample, out) if compressed else {}
    output, check = run(program["binary"], str(out), program["typed"], faults=True,
                        target=target, sample_pages=target == "fermat", sample_delay=45)
    wall = (time.monotonic_ns()-begin)*1e-9
    if output != program.setdefault("verdict", output) or digest(out) != sha:
        raise ValueError("unexpected result or decoded input changed")
    return dict(start=state, decompress=dec, checker=check, wall_s=wall,
                user_s=check["user_s"]+dec.get("user_s", 0),
                sys_s=check["sys_s"]+dec.get("sys_s", 0),
                rss_kib=max(check["rss_kib"], dec.get("rss_kib", 0)))


def bench(work):
    src = Path(str(trace)+".zst") if args.mode == "zstd" else trace
    sample = work/"source"
    out = work/"decoded" if args.mode == "zstd" else sample
    # No advice on the reference file or any other process's mapping.
    with src.open("rb") as f, sample.open("xb") as g:
        shutil.copyfileobj(f, g, 4 << 20)
        g.flush()
        os.fsync(g.fileno())
    encoded = digest(sample)
    if digest(src) != encoded:
        raise RuntimeError("copy failed")
    pairs, ratios = [], []
    for i in range(5):
        row = []
        for j in (i % 2, 1-i % 2):
            rec = trial(programs[j], sample, out, args.mode == "zstd")
            print(i+1, j, rec, file=sys.stderr, flush=True)
            row.append(dict(program=j, **rec))
        pairs.append(row)
        t = {r["program"]: r["wall_s"] for r in row}
        ratios.append(t[1]/t[0])
    if digest(sample) != encoded or any(digest(p["binary"]) != p["sha256"] for p in programs):
        raise RuntimeError("file or executable changed")
    return dict(source_sha256=encoded, source_bytes=sample.stat().st_size,
                pairs=pairs, candidate_over_c=ratios, median_ratio=statistics.median(ratios))


parser = argparse.ArgumentParser()
parser.add_argument("mode", choices=["plain", "zstd"])
parser.add_argument("--prime", action="store_true")
args = parser.parse_args()
info = machine()
target = "prime" if args.prime else "fermat"
trace = Path("build/prime.50" if args.prime else "build/fermat-pruned.50")
sha = digest(trace)
if sha != ("dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631" if args.prime else
           "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36"):
    raise ValueError("wrong trace")
zstd = shutil.which("zstd")
programs = [dict(binary=b, sha256=digest(b), typed=typed) for b, typed in
            [("build/holtrace-20261122/holtrace-verify", False), ("build/verified-holtrace", True)]]
programs[0]["image_sha256"] = check_reference(programs[0]["binary"], "original")
image = digest(programs[1]["binary"]+".image")
if image != "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f":
    raise ValueError("unexpected linked image")
if args.mode == "zstd":
    info.update(zstd_sha256=digest(zstd), zstd_version=subprocess.check_output([zstd, "--version"], text=True).strip())
with tempfile.TemporaryDirectory(dir="build") as work:
    runs = bench(Path(work))
print(json.dumps(dict(**info, mode=args.mode, programs=programs, file=str(trace), sha256=sha,
                      size=trace.stat().st_size, checker_image=image, **runs), indent=2))
