"""Alternate the order of C and Candle in five fresh pairs per first cut."""
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import time

cpu = int(os.environ.get("CPU", "18"))
os.sched_setaffinity(0, {cpu})
base = Path(__file__).parent
exe = Path("build/holtrace-20261122/holtrace-verify")
cake = Path("build/candle/candle/build/cake")
original = json.loads((base / "results.json").read_text())


def digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def c_run(ref):
    with open(ref["trace"], "rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != ref["sha256"]:
            raise ValueError("input hash")
        f.seek(0)
        t = time.monotonic()
        p = subprocess.run(["build/measure", exe], stdin=f, capture_output=True, check=True)
        wall = time.monotonic() - t
    text = p.stdout.decode()
    if not (text.startswith("verified ") and f" {ref['theorems']} thms," in text
            and f" {ref['lines']} lines," in text):
        raise ValueError(text)
    user, sys_time, rss = p.stderr.split()
    return dict(wall_s=round(wall, 6), user_s=float(user), sys_s=float(sys_time), peak_kib=int(rss))


def candle_run(name, ref):
    row = json.loads(subprocess.check_output([sys.executable, base / "probe.py", name],
                                             env=dict(os.environ, CPU=str(cpu))))
    if row.pop("cpu") != cpu:
        raise ValueError("unexpected affinity")
    for key in ("trace", "sha256", "heap_mib", "stack_mib", "lines", "theorems",
                "order_only", "other_hyp_changes", "conclusion_alpha"):
        if row.pop(key) != ref[key]:
            raise ValueError(f"{key} mismatch")
    return row


result = dict(cpu=cpu, c_sha256=digest(exe), cake_sha256=digest(cake))
for name in ("segment", "pruned"):
    ref = original[name]
    rows = []
    for i in range(5):
        row = {}
        for op in (("c", "candle") if i % 2 == 0 else ("candle", "c")):
            row[op] = c_run(ref) if op == "c" else candle_run(name, ref)
            print(name, i+1, op, row[op]["wall_s"], file=sys.stderr, flush=True)
        rows.append(row)
    c = median(r["c"]["wall_s"] for r in rows)
    replay = median(r["candle"]["replay_s"] for r in rows)
    wall = median(r["candle"]["wall_s"] for r in rows)
    result[name] = dict(sha256=ref["sha256"], c_median_s=c, replay_median_s=replay,
                        wall_median_s=wall, replay_to_c=round(replay/c, 3),
                        wall_to_c=round(wall/c, 3), pairs=rows)
print(json.dumps(result, indent=2))
