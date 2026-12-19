"""Cross original/shortened proofs with unmodified C/the released checker."""
import json
from pathlib import Path
from statistics import median
import sys
from run import check_reference, digest, machine, run


# Four balanced orders, then a pair with each input adjacent to its rewrite.
# Each treatment precedes every other treatment three times.
ORDERS = ("0132", "1203", "2310", "3021", "0213", "3120")


def study(name, variant):
    info = machine()
    with Path(__file__).with_name(f"shortening-{name}.json").open() as f:
        stats = json.load(f)
    short = stats["combined"]
    if variant in ("subsumed", "instances", "closed"):
        update = json.loads(Path(__file__).with_name(f"subsume-{name}.json").read_text())
        parent = stats["source"] if name == "prime" else short["sha256"]
        if update["source"] != parent or update["image"] != stats["image"]:
            raise ValueError("unexpected proof or checker in subsumption report")
        short = update["after"]
    steps = {"instances": ("instances",), "closed": ("instances", "closed")}
    for step in steps.get(variant, ()):
        update = json.loads(Path(__file__).with_name(f"{step}-{name}.json").read_text())
        if update["source"] != short["sha256"] or update["image"] != stats["image"]:
            raise ValueError("unexpected proof or checker in specialization report")
        short = update["after"]
    inputs = []
    for path, sha, claims in (
            (f"build/{name}-pruned.50" if name == "fermat" else "build/prime.50",
             stats["source"], stats["sequents"]["claims"]),
            (f"build/{name}-{variant}.50", short["sha256"], short["claims"])):
        if digest(path) != sha:
            raise ValueError(f"{path} does not match the shortening experiment")
        inputs.append(dict(file=path, sha256=sha, claims=claims, size=Path(path).stat().st_size))
    c, x = "build/holtrace-20261122/holtrace-verify", "build/verified-holtrace"
    image = digest(x+".image")
    if image != stats["image"]:
        raise ValueError("checker changed")
    programs = [dict(binary=c, sha256=digest(c), image=check_reference(c, "original")),
                dict(binary=x, sha256=digest(x), image=image)]
    original = ("verified 3915837298 bytes, 432453897 lines, 568791 types, 212606319 terms, "
                "109639393 infs, 109639392 thms, 25 typedefs" if name == "fermat" else
                "verified 2398513 bytes, 359399 lines, 597 types, 176338 terms, "
                "91068 infs, 91068 thms, 6 typedefs")
    verdicts = [original, short["checker"], short["reference"], short["checker"]]
    groups = []
    for order in ORDERS:
        samples = []
        for j in map(int, order):
            i, p = divmod(j, 2)
            verdict, times = run(programs[p]["binary"], inputs[i]["file"], bool(p),
                                 faults=True, target=name, sample_pages=name=="fermat",
                                 sample_delay=45, reference_verdict=verdicts[j] if not p else None)
            if verdict != verdicts[j]:
                raise ValueError(f"unexpected verdict {verdict}")
            samples.append(dict(input=i, program=p, verdict=verdict, **times))
            print(len(groups)+1, j, times, file=sys.stderr, flush=True)
        groups.append(samples)
    for record in programs + inputs:
        if digest(record.get("file", record.get("binary"))) != record["sha256"]:
            raise ValueError("artifacts changed during the comparison")
    return dict(**info, programs=programs, inputs=inputs, groups=groups,
                page_advice=False, sample_delay=45 if name=="fermat" else None)


def summarize(report):
    groups = report["groups"]
    if tuple("".join(str(s["input"]*2+s["program"]) for s in g) for g in groups) != ORDERS:
        raise ValueError("unexpected group order")
    walls = {}
    for i, label in enumerate(["original_c", "original_checker", "shortened_c", "shortened_checker"]):
        samples = [s for group in groups for s in group if s["input"]*2+s["program"]==i]
        wall = walls[i] = [s["wall_s"] for s in samples]
        print(label, "median", median(wall), "range", min(wall), max(wall),
              "user", median(s["user_s"] for s in samples),
              "system", median(s["sys_s"] for s in samples),
              "peak KiB", max(s["rss_kib"] for s in samples))
        if report["sample_delay"] is not None:
            for s in samples:
                page = s["pages"]
                if not (report["sample_delay"] <= page["elapsed_s"] < s["wall_s"]
                        and 0 <= page["anon_huge_kib"] <= page["anonymous_kib"] <= s["rss_kib"]
                        and page["anonymous_kib"] > 0):
                    raise ValueError("invalid page sample")
            print("  coverage", [round(s["pages"]["anon_huge_kib"]/s["pages"]["anonymous_kib"], 6)
                                  for s in samples])
    for key, i, j in [("rewrite_c",2,0), ("rewrite_checker",3,1),
                      ("checker_over_c_original",1,0), ("checker_over_c_shortened",3,2)]:
        ratios = [a/b for a,b in zip(walls[i],walls[j],strict=True)]
        print(key, "median", median(ratios), "range", min(ratios), max(ratios))


if __name__ == "__main__":
    variants = {(): "shortened", ("--subsume",): "subsumed", ("--instances",): "instances",
                ("--closed",): "closed"}
    if len(sys.argv)==3 and sys.argv[1]=="--summary":
        summarize(json.loads(Path(sys.argv[2]).read_text()))
    elif len(sys.argv)>=2 and sys.argv[1] in ("fermat", "prime") and tuple(sys.argv[2:]) in variants:
        print(json.dumps(study(sys.argv[1], variants[tuple(sys.argv[2:])]), indent=2))
    else:
        raise SystemExit("use (prime | fermat) [--subsume | --instances | --closed] or --summary REPORT")
