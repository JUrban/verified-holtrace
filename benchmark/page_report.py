"""Audit a paired or six-order page study and print its per-process coverage table."""
from itertools import permutations
import json
from pathlib import Path
from statistics import median
import sys


def summarize(path):
    report = json.loads(Path(path).read_text())
    programs = report["programs"]
    delay = report.get("page_sample_delay_s", 65)
    paired = "pairs" in report
    groups = ([{"samples": pair} for pair in report["pairs"]] if paired else report["triples"])
    size, sha = 3915837298, "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36"
    reference = ("verified 3915837298 bytes, 432453897 lines, 568791 types, 212606319 terms, "
                 "109639393 infs, 109639392 thms, 25 typedefs")
    sparse = paired and report["file"] == "build/fermat-sparse.50"
    if sparse:
        score = json.loads(Path(__file__).with_name("challenge-sparse.json").read_text())
        after = score["proof"]
        size, sha, reference = after["bytes"], after["sha256"], after["reference"]
        if (delay != 24 or report["claims"] != after["claims"]
                or report["checker_image"] != score["programs"]["x86"]["image"]):
            raise ValueError("unexpected sparse proof, checker or sample time")
    elif delay == 30 and paired:
        lookup = {f"build/fermat-{key}.50": key for key in ("instances", "closed", "lambda", "atoms")}
        lookup["build/fermat-atoms-partitioned.50"] = "partition-atoms"
        key = lookup.get(report["file"])
        if key is None:
            raise ValueError("unexpected specialization proof")
        data = json.loads(Path(__file__).with_name(f"{key}-fermat.json").read_text())
        after = data["after"]
        if report["claims"] != after["claims"] or "checker_image" not in report:
            raise ValueError("unexpected specialization claims or checker")
        size, sha, reference = after["bytes"], after["sha256"], after["reference"]
    elif delay not in (45, 65):
        raise ValueError("unexpected page sampling delay")
    if len(programs) != (2 if paired else 3) or report["size"] != size or report["sha256"] != sha:
        raise ValueError("unexpected programs or input")
    keys = ("c", "reserve", "start") if "c_variant" in report else ("c", "wide", "compact")
    if paired:
        keys = ("c", "start")
    names = [p["binary"].removeprefix("build/").replace("/holtrace-verify", "") for p in programs]
    if len(set(names)) != len(programs):
        raise ValueError("ambiguous program names")
    if paired:
        # The earliest pairs recorded only the full executable digests.
        legacy = {
            "typed-start": "26212ad3d218c3e765f10617eaf27cd3d2093133f69bf5a6dda1966f0287db98",
            "typed-start-base": "26fec9258f16c191d28955426cb3d2c8dac567b39958c61cfc435685c7ce06b4",
        }
        images = {
            "checker-fused": "9694458574115110f84344dc471459ce122374d9fe0c488f3e79721b0bf3b11f",
            "verified-holtrace": "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f",
            "typed": "c42697cd477d2c333d21cf851c3d968b0dcbffe0c048b8f4d9b4362c19192edc",
            "typed-mask": "7815c641bcebe364abf05560924b757256e3d2e18ff6b2a6a080ee27e668c063",
            "typed-near": "2c2026f327b537db4eab1a487537d02436e0038ac28487badec47331994ee4e8",
            "typed-quartet": "7bb1667bef311885d89290b543c0bac2db1492a6626c4929f5070b1fd643efc3",
            "typed-marker": "6bf2b259bdbb67d4ea9e40fe3e62d3db2975ca60a6789262456bdfbec835aee9",
            "typed-refs": "44347f7a37566b3f1c4cca6981e698a4abd3aff4aa8066c1b963baac2a1677a2",
            "typed-late": "83db34c2f53ba4ac31f5f4c63bea1406f17d72f442d8d2e985c180b7256e4092",
            "typed-scan": "60cb8cf93942531ed1f4bb9c970923841c080802a221a6c024ba8032dbf5d63b",
        }
        variant = names[1].removesuffix("-base").removesuffix("-start")
        if sparse:
            advice = report["page_advice"]
            control = "snapshot" if advice else "base"
            baseline = json.loads(Path(__file__).with_name(f"paired-checker-{control}.json").read_text())
            if (names[1] != "verified-holtrace" or advice != ("c_variant" in report)
                    or report.get("c_variant") != baseline.get("c_variant")
                    or programs[0]["image_sha256"] != baseline["programs"][0]["image_sha256"]):
                raise ValueError("unexpected sparse checker or C control")
        if delay == 30 and variant not in ("verified-holtrace", "checker-fused"):
            raise ValueError("wrong checker for shorter proof")
        if variant in ("verified-holtrace", "checker-fused"):
            if delay == 30 and data["image"] != images["verified-holtrace"]:
                raise ValueError("unrecognized specialization control")
            thp = "c_variant" in report
            if (names[0] != ("reference-snapshot" if thp else "holtrace-20261122")
                    or report.get("checker_arguments") != (
                        (["--huge-pages"] if thp else []) + ["fermat", report["file"]])):
                raise ValueError("unexpected combined checker arguments or C control")
        if "checker_image" in report:
            if report["checker_image"] != images[variant]:
                raise ValueError("unexpected checker image")
        elif programs[1]["sha256"] != legacy[names[1]]:
            raise ValueError("unexpected legacy checker")
    for program, name in zip(programs, names):
        if name.startswith("typed-") or name in ("verified-holtrace", "checker-fused"):
            expected = "accepted fermat statement with 26 declaration checks"
        else:
            expected = reference
        if program["verdict"] != expected:
            raise ValueError("unexpected Fermat verdict", name)
    orders = [tuple(s["program"] for s in g["samples"]) for g in groups]
    if paired:
        expected_orders = [(0, 1), (1, 0)] * 2
        if not sparse:
            expected_orders.append((0, 1))
        if orders != expected_orders:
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
            if not (delay <= when < wall and anon > 0 and 0 <= huge <= anon <= sample["rss_kib"]):
                raise ValueError("invalid page sample", sample)
            times[j] = wall
            coverage[j].append(huge / anon)
            print(f"| {number} | `{names[j]}` | {wall:.3f} | {when:.3f} | "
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
    if paired:
        print(f"\nMedian within-pair wall-time ratio (`{names[1]}` / `{names[0]}`) "
              f"was {median(ratios):.4f}, ranging from {min(ratios):.4f} to {max(ratios):.4f}.")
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


def archive():
    print("""# Huge-page coverage during pruned FLT checking

Each row measures a fresh process on one core. Wall time includes allocation,
reading the warm input, checking it and exiting. The parent sampled
`smaps_rollup` on the same core 24 seconds after launch for the published
sparse proof, 30 seconds for other shortened proofs, 45 seconds for the
newer original-file pairs and 65 seconds for the earlier series. Coverage is
`AnonHugePages / Anonymous` at that instant. The samples give each program
equal elapsed time to allocate memory. The programs can have reached
different points in the file.

The [experiment notes](../RESULTS.md#measuring-actual-page-coverage)
describe each allocation policy. `holtrace-20261122` is the upstream
C checker. `reference-…` programs use modified C allocation. `typed-…`,
`verified-holtrace` and `checker-fused` use the x86 checker. Times are in seconds, memory in KiB.
Run `make test-pages` to check this report against the raw data.""")
    for title, name in (
        ("Published sparse proof against the reserved C snapshot", "paired-sparse-snapshot"),
        ("Published sparse proof against unmodified C", "paired-sparse-base"),
        ("Neither program requests huge pages", "paired-base"),
        ("C vectors and input snapshot reserved", "paired-snapshot"),
        ("Direct projection against the reserved C snapshot", "paired-mask-snapshot"),
        ("Locality against the reserved C snapshot", "paired-near-snapshot"),
        ("Locality without page advice", "paired-near-base"),
        ("Fused reader against the reserved C snapshot", "paired-scan-snapshot"),
        ("Fused reader without page advice", "paired-scan-base"),
        ("Direct dispatch against the reserved C snapshot", "paired-late-snapshot"),
        ("Direct dispatch without page advice", "paired-late-base"),
        ("Combined checker against the reserved C snapshot", "paired-checker-snapshot"),
        ("Combined checker against unmodified C", "paired-checker-base"),
        ("Fused application against unmodified C", "paired-fused-base"),
        ("89,833,265 claims against the reserved C snapshot", "paired-instances-snapshot"),
        ("86,840,379 claims against the reserved C snapshot", "paired-closed-snapshot"),
        ("Fused application, 81,168,680 claims against the reserved C snapshot", "paired-fused-atoms"),
        ("Fused application with term placement against the reserved C snapshot", "paired-fused-partition"),
        ("C vector allocation controls", "all-hints"),
        ("Page advice only in the x86 launchers", "thp-triples"),
    ):
        path = Path(__file__).with_name(name+".json")
        cpu = json.loads(path.read_text())["cpu"]
        print(f"\n## {title}\n\n[Raw measurements]({name}.json) on CPU {cpu}\n")
        summarize(path)


if __name__ == "__main__":
    if sys.argv[1:] == ["--archive"]:
        archive()
    else:
        summarize(sys.argv[1])
