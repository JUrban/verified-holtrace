"""Audit a paired or six-order page study and print its per-process coverage table."""
from itertools import permutations
import json
from pathlib import Path
from statistics import median
import sys


def summarize(path):
    report = json.loads(Path(path).read_text())
    programs = report["programs"]
    paired = "pairs" in report
    groups = ([{"samples": pair} for pair in report["pairs"]] if paired else report["triples"])
    if len(programs) != (2 if paired else 3) or report["size"] != 3915837298 or report["sha256"] != (
            "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36"):
        raise ValueError("unexpected programs or input")
    keys = ("c", "reserve", "start") if "c_variant" in report else ("c", "wide", "compact")
    if paired:
        keys = ("c", "start")
    orders = [tuple(s["program"] for s in g["samples"]) for g in groups]
    if paired:
        if orders != [(0, 1), (1, 0), (0, 1), (1, 0), (0, 1)]:
            raise ValueError("unexpected paired order")
    elif sorted(orders) != list(permutations(range(3))):
        raise ValueError("missing or repeated order")
    print("| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |")
    print("|---:|---|---:|---:|---:|---:|---:|")
    ratios = []
    coverage = [[] for _ in programs]
    for number, g in enumerate(groups, 1):
        times = {}
        for sample in g["samples"]:
            j, pages = sample["program"], sample["pages"]
            wall, when = sample["wall_s"], pages["elapsed_s"]
            huge, anon = pages["anon_huge_kib"], pages["anonymous_kib"]
            if not (65 <= when < wall and anon > 0 and 0 <= huge <= anon <= sample["rss_kib"]):
                raise ValueError("invalid page sample", sample)
            times[j] = wall
            coverage[j].append(huge / anon)
            print(f"| {number} | {keys[j]} | {wall:.3f} | {when:.3f} | "
                  f"{huge:,} | {anon:,} | {huge/anon:.4%} |")
        if paired:
            ratios.append(times[1] / times[0])
            continue
        for a, b in ((1, 0), (2, 0), (2, 1)):
            key = f"{keys[a]}_over_{keys[b]}"
            if times[a] / times[b] != g[key]:
                raise ValueError("incorrect within-group ratio", number, key)
            if median(row[key] for row in groups) != report["median_ratios"][key]:
                raise ValueError("incorrect median ratio", key)
    if paired and (ratios != report["candidate_over_c"] or median(ratios) != report["median_ratio"]):
        raise ValueError("incorrect paired ratios")
    print("\n| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for j, p in enumerate(programs):
        rows = [s for g in groups for s in g["samples"] if s["program"] == j]
        wall = [r["wall_s"] for r in rows]
        if median(wall) != p["median_s"] or [min(wall), max(wall)] != p["range_s"]:
            raise ValueError("incorrect timing summary", p["binary"])
        print(f"| `{p['binary']}` | {median(wall):.3f} | {min(wall):.3f}–{max(wall):.3f} | "
              f"{median(r['user_s'] for r in rows):.3f} | {median(r['sys_s'] for r in rows):.3f} | "
              f"{max(r['rss_kib'] for r in rows):,} | "
              f"{min(coverage[j]):.4%}–{max(coverage[j]):.4%} |")


if __name__ == "__main__":
    summarize(sys.argv[1])
