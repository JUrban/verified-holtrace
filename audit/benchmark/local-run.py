"""Screen experimental hashes, record readers and dispatch variants."""
import json
from pathlib import Path
import subprocess
import sys
from run import digest, machine, run

info = machine()
flags = sys.argv[1:]
if flags not in ([], ["--full"], ["--frame"], ["--frame", "--full"], ["--shortcut"], ["--late"], ["--atom"], ["--offset"], ["--narrow"], ["--quick"], ["--refs"], ["--marker"], ["--marker", "--long"], ["--octets"], ["--fused"], ["--fused", "--long"]):
    raise SystemExit("use [--frame] [--full] or --shortcut, --late, --atom, --offset, --narrow, --quick, --refs, --marker [--long], --octets")
full = "--full" in flags
if full:
    trace = Path("build/fermat-pruned.50")
    sha = "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36"
elif "--long" in flags:
    trace = Path("build/anchor-512.50")
    sha = "d673fa6d7f251dc81bad8080264a40813332eb2a369d8653ea10e5bb554705fa"
else:
    trace = Path("build/anchor-128.50")
    sha = "89b5d0326dfb6c3429ba00c12de16c7057b4ea2f7699426c72faf1ab845aeb32"
if digest(trace) != sha:
    raise ValueError("unexpected proof")
names = ["typed-mask-start", "local-control", "local-low", "local-mix", "local-sum"]
if "--fused" in flags:
    names = [f"fused-{i}" for i in range(4)]
if "--frame" in flags:
    names = ["typed-near-start", "frame-byte", "frame-quad"]
if "--shortcut" in flags:
    names = ["frame-byte", "shortcut-1", "shortcut-2", "shortcut-3"]
if "--late" in flags:
    names = ["frame-byte", "shortcut-3", "shortcut-4", "shortcut-5"]
if "--refs" in flags:
    names = ["typed-late-start"] + [f"refs-{mode}" for mode in range(4)]
if "--marker" in flags:
    bits = (0, 19) if "--long" in flags else (31, 0, 15, 19)
    names = ["typed-refs-start"] + [f"marker-{bit}" for bit in bits]
if "--octets" in flags:
    names = ["typed-refs-start", "octets-4", "octets-8"]
if "--quick" in flags:
    names = ["typed-late-start", "quick-1", "quick-2", "quick-3"]
if "--atom" in flags:
    names = ["typed-late-start"] + [f"bucket-{width}-10" for width in (25,22,20)]
if "--offset" in flags:
    names = ["typed-late-start"] + [f"bucket-28-{bits}" for bits in (7,12,15)]
if "--narrow" in flags:
    names = ["typed-late-start"] + [f"bucket-28-{bits}" for bits in (4,6,7,8)]
programs = [dict(binary="build/"+name, sha256=digest("build/"+name),
                 image=digest(f"build/{name}.image")) for name in names]
order = list(range(len(names)))
samples = []
for i in range(1 if full else len(names)):
    for j in order[i:]+order[:i]:
        binary = programs[j]["binary"]
        if full:
            verdict, timing = run(binary, str(trace), True)
        else:
            p = subprocess.run(["build/measure", binary, "--latency", "anchors", trace],
                               capture_output=True, check=True)
            verdict = p.stdout.decode().strip()
            if verdict != "accepted anchors statement with 26 declaration checks":
                raise ValueError("unexpected result")
            wall, minor, user, system, rss = p.stderr.split()
            timing = dict(wall_s=float(wall), minor_faults=int(minor), user_s=float(user),
                          sys_s=float(system), rss_kib=int(rss))
        if verdict != programs[j].setdefault("verdict", verdict):
            raise ValueError("verdict changed")
        print(names[j], timing, file=sys.stderr, flush=True)
        samples.append(dict(program=j, **timing))
if digest(trace) != sha or any(digest(row["binary"]) != row["sha256"] for row in programs):
    raise ValueError("input or binary changed")
print(json.dumps(dict(**info, programs=programs, samples=samples, trace=str(trace),
                      sha256=sha, size=trace.stat().st_size), indent=2))
