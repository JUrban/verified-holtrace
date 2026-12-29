"""Score a native Fermat proof on the fixed x86 and upstream C checkers."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from run import machine, digest, check_reference, run
from shortening import report_native

IMAGE = "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f"
CONTROL = "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36"
C = "build/holtrace-20261122/holtrace-verify"
X = "build/verified-holtrace"


def programs():
    with tempfile.TemporaryDirectory() as work:
        image = Path(work)/"image"
        subprocess.run(["objcopy","-O","binary","-j",".ht_start",X,image], check=True)
        if digest(image) != IMAGE or image.stat().st_size != 26621:
            raise ValueError("unexpected linked checker section")
    return dict(c=dict(binary=C, elf=digest(C), image=check_reference(C,"original")),
                x86=dict(binary=X, elf=digest(X), image=IMAGE))


def score(path, reverse=False, control=False):
    host = machine()
    tools = programs()
    before = digest(path)
    if control and before != CONTROL:
        raise ValueError("wrong control")
    samples, results = {}, {}
    for key in (("x86","c") if reverse else ("c","x86")):
        results[key], samples[key] = run(tools[key]["binary"], str(path), key == "x86",
                                         faults=True, target="fermat")
        print(path, key, samples[key], file=sys.stderr, flush=True)
    stats = report_native(path,"fermat",results["c"],results["x86"])
    if stats["sha256"] != before or programs() != tools:
        raise ValueError("file or executable changed")
    return dict(**host, programs=tools, page_advice=False, file=str(path), proof=stats,
                order=list(samples), samples=samples)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("proof", type=Path)
    cli.add_argument("--control", action="store_true")
    cli.add_argument("--reverse", action="store_true")
    args = cli.parse_args()
    print(json.dumps(score(args.proof,args.reverse,args.control), indent=2))
