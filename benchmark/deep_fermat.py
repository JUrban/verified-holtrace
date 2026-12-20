"""Time the self-check and Fermat with one ELF, alternating Fermat with the release."""
import json
import os
from pathlib import Path
from statistics import median
import sys

from machine_proof import DEEP, RELEASE, image, measure
from run import digest, machine, run


def main():
    info = machine()
    delay = int(os.environ.get("SAMPLE_AT", "24"))
    if delay < 1:
        raise ValueError("SAMPLE_AT must be a positive number of seconds")
    here = Path(__file__).parent
    published = json.loads((here / "challenge-sparse.json").read_text())["proof"]
    own = json.loads((here / "machine-deep.json").read_text())
    sparse = "build/fermat-sparse.50"
    proof = Path("build/self-deep/machine-pruned.50")
    deep = "build/self-deep/check-machine"
    programs = {}
    for key, binary, expected in (("release", "build/verified-holtrace", RELEASE), ("deep", deep, DEEP)):
        if image(binary) != expected:
            raise ValueError(f"wrong checker section in {binary}")
        programs[key] = dict(binary=binary, sha256=digest(binary), image=expected)

    if digest(proof) != own["source"]:
        raise ValueError("wrong machine proof")
    check = measure(deep, proof, "machine", str(proof))
    if check["verdict"] != own["checker"]["verdict"]:
        raise ValueError(check)
    info["self_check"] = dict(program="deep", file=str(proof), sha256=own["source"],
                              page_advice=False, **check)

    if digest(sparse) != published["sha256"]:  # also warm the page cache
        raise ValueError("wrong Fermat proof")
    pairs, ratios = [], []
    for i in range(4):
        order = ["release", "deep"] if i % 2 == 0 else ["deep", "release"]
        pair = []
        for key in order:
            program = programs[key]
            verdict, sample = run(program["binary"], sparse, True, huge_pages=True,
                                  sample_pages=True, sample_delay=delay)
            program["verdict"] = verdict
            pair.append(dict(program=key, **sample))
            print(i + 1, pair[-1], file=sys.stderr, flush=True)
        pairs.append(pair)
        wall = {r["program"]: r["wall_s"] for r in pair}
        ratios.append(wall["deep"] / wall["release"])
    for key, program in programs.items():
        if digest(program["binary"]) != program["sha256"]:
            raise ValueError("binary changed")
        times = [r["wall_s"] for pair in pairs for r in pair if r["program"] == key]
        program.update(median_s=median(times), range_s=[min(times), max(times)])
    if digest(sparse) != published["sha256"] or digest(proof) != own["source"]:
        raise ValueError("input changed")
    print(json.dumps(dict(**info, file=sparse, sha256=published["sha256"], claims=published["claims"],
                          page_advice=True, programs=programs, pairs=pairs, deep_over_release=ratios,
                          median_ratio=median(ratios)), indent=2))


if __name__ == "__main__":
    main()
