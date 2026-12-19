"""Cross two checker images or native proofs on the same core."""
from pathlib import Path
from statistics import median
import argparse
import json
import sys
from run import digest, machine, run


images = {"verified-holtrace": "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f",
          "checker-fused": "9694458574115110f84344dc471459ce122374d9fe0c488f3e79721b0bf3b11f"}


def treatment(name, proof):
    binary = "build/"+name
    path = f"build/fermat-{proof}.50"
    if proof == "pruned":
        sha = "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36"
        claims = 109639392
    else:
        stem = {"closed": "closed", "aligned": "align", "separated": "separate",
                "partitioned": "partition"}[proof]
        report = json.loads(Path(__file__).with_name(f"{stem}-fermat.json").read_text())
        sha = report["after"]["sha256"]
        claims = report["after"]["claims"]
    if digest(path) != sha or digest(binary+".image") != images[name]:
        raise ValueError(f"unrecognized {proof} or image for {name}")
    return dict(binary=binary, elf=digest(binary), image=images[name], path=path,
                sha256=sha, claims=claims)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("experiment", choices=["fused", "aligned", "separated", "partitioned"])
    parser.add_argument("--huge-pages", action="store_true")
    args = parser.parse_args()
    info = machine()
    if args.experiment == "fused":
        tasks = [treatment(name, "pruned") for name in images]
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
    main()
