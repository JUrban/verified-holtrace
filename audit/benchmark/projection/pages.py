"""Time x86 named interning and projection with three page policies on Linux."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys


def digest(path):
    with open(path, "rb") as f:
        h = sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def run(path, policy):
    p = subprocess.run(["build/project-diff", "skip", path], capture_output=True,
                       check=True, text=True, env=dict(os.environ, HT_TABLE_PAGES=policy))
    phase = {}
    for line in p.stderr.splitlines():
        if line.startswith("table "):
            _, name, mode, seconds, faults, huge = line.split()
            assert policy == mode and name not in phase
            phase[name] = dict(seconds=float(seconds), minor_faults=int(faults),
                               anon_huge_kib=int(huge))
    assert set(phase) == {"named", "projection"}
    stats = json.loads(p.stdout)
    return {k: stats[k] for k in ("terms", "nodes", "claims", "id_digest")}, phase


if __name__ == "__main__":
    path = Path("build/seg.0001.50.proj")
    cpu = int(os.environ.get("CPU", "18"))
    os.sched_setaffinity(0, {cpu})
    policies = ["base", "default", "huge"]
    output = dict(input=path.name, input_sha256=digest(path), cpu=cpu,
                  kernel=platform.release(), heads_bytes=1 << 27,
                  sections={k: digest("build/project-"+k+".bin") for k in ("diff", "bind")})
    samples = {k: [] for k in policies}
    for i in range(6):
        order = policies[i % 3:] + policies[:i % 3]
        for k in order:
            stats, result = run(path, k)
            assert stats == output.setdefault("counts", stats)
            print(i, k, result, file=sys.stderr, flush=True)
            if i:
                samples[k].append(result)
    output["medians"] = {k: {phase: {m: median(x[phase][m] for x in rows)
                                    for m in rows[0][phase]} for phase in rows[0]}
                         for k, rows in samples.items()}
    output["samples"] = samples
    print(json.dumps(output, indent=2))
