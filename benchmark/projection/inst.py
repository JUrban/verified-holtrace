"""Compare projected substitution against the claims, with and without a type filter."""
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys

cpu = int(os.environ.get("CPU", "18"))
os.sched_setaffinity(0, {cpu})


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def measure(source):
    path = Path("build") / (source.name + ".inst")
    modes = {"plain": {}, "type_mask": {}}
    expected = None
    for i in range(6):
        for name in (list(modes) if i % 2 == 0 else list(reversed(modes))):
            env = dict(os.environ)
            for flag in ["HT_TYPE_MASK", "HT_MUTATE"]:
                env.pop(flag, None)
            if name == "type_mask":
                env["HT_TYPE_MASK"] = "1"
            if i == 0:
                env["HT_MUTATE"] = "1"
            run = subprocess.run(["build/project-inst", "skip", path], capture_output=True, env=env)
            if run.returncode:
                raise RuntimeError(run.stderr.decode())
            s, t, timing = map(json.loads, run.stderr.splitlines())
            for row, rule in [(s, "S"), (t, "T")]:
                assert row["rule"] == rule and row.pop("mutations") == (row["calls"] if i == 0 else 0)
            signature = [s] + [t[k] for k in ("calls", "pairs", "hyps", "attempts", "reordered", "collapsed")]
            if expected is not None and signature != expected:
                raise ValueError(f"{name} changed results")
            expected = signature
            result = modes[name]
            for key, row in [("S", s), ("T", t)]:
                if row != result.setdefault(key, row):
                    raise ValueError("changing substitution profile")
            if i:
                timing["total_s"] = round(sum(timing.values()), 6)
                result.setdefault("samples", []).append(timing)
            print(source.name, i, name, timing, file=sys.stderr, flush=True)
    for rule in ("S", "T"):
        counted = subprocess.run(["grep", "-ac", "^"+rule, source], capture_output=True)
        if counted.returncode not in (0, 1):
            counted.check_returncode()
        raw = int(counted.stdout)
        if raw != modes["plain"][rule]["calls"]:
            raise ValueError(f"{rule} count disagrees with trace")
    for result in modes.values():
        for key in ["filter_s", "compare_s", "total_s"]:
            result["median_" + key] = statistics.median(x[key] for x in result["samples"])
    return dict(file=source.name, sha256=digest(source), extracted_sha256=digest(path),
                mutations=expected[0]["calls"]+expected[1], modes=modes)


print(json.dumps(dict(cpu=cpu, gcc=subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
                      inputs=[measure(Path(arg)) for arg in sys.argv[1:]]), indent=2))
