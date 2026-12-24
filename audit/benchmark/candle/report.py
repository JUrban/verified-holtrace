"""Combine timed Candle runs with already measured C baselines."""
import hashlib
import json
from pathlib import Path
from statistics import median


def collect(name, baseline):
    data = json.loads(Path(baseline).read_text())
    rows = list(map(json.loads, Path(f"build/candle-{name}.jsonl").read_text().splitlines()))
    if len(rows) != 5:
        raise ValueError(f"{name} needs exactly five fresh processes")
    shared = {}
    for key in ("trace", "sha256", "cpu", "heap_mib", "stack_mib", "lines",
                "theorems", "order_only", "other_hyp_changes", "conclusion_alpha"):
        shared[key], = {row.pop(key) for row in rows}
    trace, = [t for t in data["inputs"] if t["sha256"] == shared["sha256"]]
    if (data["cpu"] != shared["cpu"] or len(trace["samples"]) != len(rows)
            or f" {shared['theorems']} thms," not in trace["verdict"]
            or f" {shared['lines']} lines," not in trace["verdict"]):
        raise ValueError(f"inconsistent C baseline for {name}")
    c = median(t["wall_s"] for t in trace["samples"])
    times = {key: median(r[key] for r in rows) for key in ("startup_s", "replay_s", "wall_s")}
    replay = times["replay_s"]
    return dict(**shared, size=trace["size"], c_source=baseline, c_median_s=c,
                medians=times, replay_to_c=round(replay / c, 3),
                wall_to_c=round(times["wall_s"] / c, 3), samples=rows)


exe = Path("build/candle/candle/build/cake")
print(json.dumps(dict(cake_sha256=hashlib.sha256(exe.read_bytes()).hexdigest(),
                      prime=collect("prime", "benchmark/candle/prime-c.json"),
                      segment=collect("segment", "benchmark/segment.json"),
                      pruned=collect("pruned", "benchmark/segment.json")), indent=2))
