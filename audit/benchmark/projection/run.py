"""Compare representations and validate hypothesis operations on decoded data."""
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys

cpu = int(os.environ.get("CPU", "18"))
os.sched_setaffinity(0, {cpu})
modes = ["named", "naive", "memo", "skip", "both"]


def sha(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def measure(src):
    path = Path("build") / (src.name + ".proj")
    samples = {key: [] for key in modes}
    common = {}
    check = None
    for i in range(len(modes)):
        for mode in modes[i:] + modes[:i]:
            row = json.loads(subprocess.check_output(["build/project", mode, path]))
            timing = {k: row.pop(k) for k in ("project_s", "sets_s", "rss_kib")}
            if row["mode"] != mode or row != common.setdefault(mode, row):
                raise ValueError(f"{mode} results changed")
            if mode != "named":
                signature = [row[k] for k in ("terms", "nodes", "id_digest", "checked_sets",
                             "deletes", "free_checks", "naive_visits")]
                if check and signature != check:
                    raise ValueError(f"projection mismatch at {mode}")
                check = signature
            if mode == "naive" and row["visits"] != row["naive_visits"]:
                raise ValueError("expanded size estimate mismatch")
            samples[mode].append(timing)
            print(src.name, mode, timing, file=sys.stderr, flush=True)
    for mode, series in samples.items():
        stats = common[mode]
        stats["samples"] = series
        for key in ("project_s", "sets_s"):
            stats["median_" + key] = statistics.median(x[key] for x in series)
    return dict(file=src.name, sha256=sha(src), extracted_sha256=sha(path), modes=common)


print(json.dumps(dict(cpu=cpu, gcc=subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
    inputs=[measure(Path(f)) for f in sys.argv[1:]]), indent=2))
