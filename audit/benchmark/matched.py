"""Cross two checker images or native proofs on the same core."""
from pathlib import Path
from statistics import median
import argparse
import json
import sys
from run import digest, machine, run


images = {"verified-holtrace": "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f",
          "checker-fused": "9694458574115110f84344dc471459ce122374d9fe0c488f3e79721b0bf3b11f"}


def identity(proof):
    if proof == "pruned":
        sha = "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36"
        claims = 109639392
    else:
        stem = {"closed": "closed", "aligned": "align", "separated": "separate",
                "partitioned": "partition", "atoms": "atoms",
                "atoms-partitioned": "partition-atoms"}[proof]
        report = json.loads(Path(__file__).with_name(f"{stem}-fermat.json").read_text())
        sha = report["after"]["sha256"]
        claims = report["after"]["claims"]
    return sha, claims


def treatment(name, proof):
    binary = "build/"+name
    path = f"build/fermat-{proof}.50"
    sha, claims = identity(proof)
    if digest(path) != sha or digest(binary+".image") != images[name]:
        raise ValueError(f"unrecognized {proof} or image for {name}")
    return dict(binary=binary, elf=digest(binary), image=images[name], path=path,
                sha256=sha, claims=claims)


def summarize(path):
    report = json.loads(Path(path).read_text())
    a, b = report["treatments"]
    if a["binary"] == "build/checker-fused":
        if (b["binary"] != a["binary"] or a["elf"] != b["elf"]
                or a["path"] != "build/fermat-atoms.50" or b["path"] != "build/fermat-atoms-partitioned.50"):
            raise ValueError("unexpected comparison for the fused image")
    elif a["binary"] != "build/verified-holtrace":
        raise ValueError("unexpected control")
    elif a["binary"] == b["binary"]:
        valid = {f"build/fermat-{k}.50" for k in ("aligned","separated","partitioned")}
        if (a["elf"] != b["elf"] or a["path"] != "build/fermat-closed.50"
                or b["path"] not in valid):
            raise ValueError("different programs or wrong baseline in input comparison")
    elif (a["path"] != "build/fermat-pruned.50" or a["path"] != b["path"]
          or b["binary"] != "build/checker-fused"):
        raise ValueError("different proofs or wrong programs in code comparison")
    for spec in (a, b):
        name = spec["binary"].removeprefix("build/")
        proof = spec["path"].removeprefix("build/fermat-").removesuffix(".50")
        if (spec["image"] != images[name] or spec["path"] != f"build/fermat-{proof}.50"
                or identity(proof) != (spec["sha256"], spec["claims"])):
            raise ValueError("unexpected input or checker")
    results = [[], []]
    ratios = []
    user = []
    for i, pair in enumerate(report["pairs"]):
        if [r["treatment"] for r in pair] != [i%2, 1-i%2]:
            raise ValueError("unexpected treatment order")
        for r in pair:
            page = r["pages"]
            if (r["verdict"] != "accepted fermat statement with 26 declaration checks"
                    or not 30 <= page["elapsed_s"] < r["wall_s"]
                    or not 0 <= page["anon_huge_kib"] <= page["anonymous_kib"] <= r["rss_kib"]
                    or not page["anonymous_kib"]):
                raise ValueError("unexpected verdict or sample")
            results[r["treatment"]].append(r)
        x, y = (rows[-1] for rows in results)
        ratios.append(y["wall_s"]/x["wall_s"])
        user.append(y["user_s"]/x["user_s"])
    if (len(ratios) != 6 or ratios != report["ratios"]
            or median(ratios) != report["median_ratio"]):
        raise ValueError("inconsistent ratios")
    print("CPU",report["cpu"],"huge pages requested",report["huge_pages"])
    for spec, rows in zip((a, b), results):
        print(spec["binary"], spec["path"])
        for key in ("wall_s", "user_s", "sys_s", "rss_kib", "minor_faults"):
            values = [r[key] for r in rows]
            print(key, "median", median(values), "range", min(values), max(values))
        coverage = [r["pages"]["anon_huge_kib"]/r["pages"]["anonymous_kib"] for r in rows]
        print("coverage", min(coverage), max(coverage))
    for label, values in (("wall",ratios), ("user",user)):
        print(label, "median ratio", median(values), "pairs", *(round(r,5) for r in values))


def profile_summary(profile, run):
    """Match the sampled checker section and proof to a timed layout."""
    stats = profile["stats"]
    pools = profile["pools"]
    if (run["binary"] != "build/checker-fused" or not profile["full"]
            or profile["image"] != run["image"] or run["image"] != images["checker-fused"]
            or (profile["sha256"], stats["claims"]) != (run["sha256"], run["claims"])
            or profile["code"] != "0da7dec2498b598b297153001f479c08677e30f4bbfd2e64e3443fa06f33680b"):
        raise ValueError("profile and timing inputs or images differ")
    direct = profile["direct_by_bit"][15]
    entries = pools["projection"]["entries"]
    samples = profile["total"]
    if (stats["required"] or stats["pending"] or direct+entries != stats["projected"]
            or stats["terms"] != pools["terms"]["entries"] or stats["cache"] != stats["nodes"]
            or samples <= 0 or samples != sum(n for _, n in profile["histogram"])
            or samples != sum(n for _, n in profile["parts"])):
        raise ValueError("inconsistent completed profile")
    return dict(terms=stats["terms"], direct=direct, dictionary=entries,
                close_visits=stats["fuel_used"], samples=samples,
                interner_share=(profile["locality_binder"]+profile["binder"])/samples)


def profiles(folder):
    # The sampler uses a different adapter. Compare the linked checker
    # image and input here. The layout timings use the same ELF in both arms.
    timed = Path(__file__).with_name("partition-atoms-pairs.json")
    for key, run in zip(("atoms", "atoms-partitioned"),
                        json.loads(timed.read_text())["treatments"], strict=True):
        if (run["sha256"], run["claims"]) != identity(key):
            raise ValueError("wrong certificate in layout comparison")
        profile = json.loads((Path(folder)/f"typed-fused-profile-{key}.json").read_text())
        print(key, profile_summary(profile, run))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("experiment", choices=["fused", "aligned", "separated", "partitioned", "atoms-partitioned"])
    parser.add_argument("--huge-pages", action="store_true")
    args = parser.parse_args()
    info = machine()
    if args.experiment == "fused":
        tasks = [treatment(name, "pruned") for name in images]
    elif args.experiment == "atoms-partitioned":
        tasks = [treatment("checker-fused", key) for key in ("atoms", args.experiment)]
    else:
        tasks = [treatment("verified-holtrace", key) for key in ("closed", args.experiment)]
    pairs, ratios = [], []
    for i in range(6):
        pair = []
        for j in (i%2, 1-i%2):
            spec = tasks[j]
            verdict, row = run(spec["binary"], spec["path"], True, sample_pages=True,
                               sample_delay=30, huge_pages=args.huge_pages)
            pair.append(dict(treatment=j, verdict=verdict, **row))
            print(i, j, row, file=sys.stderr, flush=True)
        a, b = sorted(pair, key=lambda x:x["treatment"])
        ratios.append(b["wall_s"]/a["wall_s"])
        pairs.append(pair)
    for spec in tasks:
        if (digest(spec["binary"])!=spec["elf"] or digest(spec["binary"]+".image")!=spec["image"]
                or digest(spec["path"])!=spec["sha256"]):
            raise ValueError("artifacts changed during comparison")
    print(json.dumps(dict(**info, treatments=tasks, pairs=pairs, ratios=ratios,
                          median_ratio=median(ratios), huge_pages=args.huge_pages), indent=2))


if __name__ == "__main__":
    if len(sys.argv)==3 and sys.argv[1]=="--summary":
        summarize(sys.argv[2])
    elif len(sys.argv)==3 and sys.argv[1]=="--profiles":
        profiles(sys.argv[2])
    else:
        main()
