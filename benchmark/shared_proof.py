"""Reproduce the full shared-lemma FLT certificate and score it from scratch."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from challenge import score
from shortening import sha

SOURCE = Path("build/fermat-norms.50")
SHARED = Path("build/fermat-shared.50")
LIFTED = Path("build/fermat-lifted.50")
MERGED = Path("build/fermat-merged.50")
SPARSE = Path("build/fermat-sparse.50")
SUBSUMED = "e53a3ec8483d82d39fb513197250a837ac218ec6e29174c8064f230531d2c0d1"
FIRST = "66766aefdf4ce63b0a5aa6e6f599e2e8897df66d837f0203a91116957fa0eb47"
POLY = "3def1a7e87aa63cef4201b1763e1cd44edce95cc6716d0520c877f93ff3f2011"
NET = "a3fb50c242cdc0bd4d3180d057237fb7506e1801600e639c199d3b2afa6bfa37"


def check(path, expected):
    if path.is_symlink() or not path.is_file() or sha(path) != expected:
        raise ValueError(f"unrecognized proof {path}")


def repack(src, out, *options):
    with out.open("xb") as stream:
        subprocess.run(["build/repack",src,*options], stdout=stream, check=True)


def generate(folder):
    check(SOURCE, report("norms")["proof"]["sha256"])
    poly, net = folder/"poly", folder/"net"
    subprocess.run(["build/sequents",SOURCE,"--poly",poly], stdout=sys.stderr, check=True)
    check(poly, POLY)
    repack(poly,net,"--cuts","--match","--partition")
    check(net, NET)
    poly.unlink()
    # Prune before counting uses. A combined invocation makes different
    # sharing decisions because some old uses have yet to disappear.
    out = folder/"proof"
    repack(net,out,"--schemes","--partition")
    return out


def learn(folder):
    check(SHARED, report("shared")["proof"]["sha256"])
    first, out = folder/"first", folder/"proof"
    repack(SHARED,first,"--lift","--partition")
    check(first,FIRST)
    repack(first,out,"--lift","--partition")
    return out


def merge(folder):
    check(LIFTED, report("lifted")["proof"]["sha256"])
    subsumed, out = folder/"subsumed", folder/"proof"
    subprocess.run(["build/sequents",LIFTED,"--subsume",subsumed], stdout=sys.stderr, check=True)
    check(subsumed,SUBSUMED)
    repack(subsumed,out,"--merge","--cuts","--partition")
    return out


def sparse(folder):
    check(MERGED, report("merged")["proof"]["sha256"])
    out = folder/"proof"
    repack(MERGED,out,"--sparse")
    return out


def report(stage):
    return json.loads(Path(__file__).with_name(f"challenge-{stage}.json").read_text())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fresh", action="store_true")
    stages = parser.add_mutually_exclusive_group()
    parser.set_defaults(stage="shared")
    for option,name in [("--lift","lifted"),("--merge","merged"),("--sparse","sparse")]:
        stages.add_argument(option, dest="stage", action="store_const", const=name)
    args = parser.parse_args()
    name = args.stage
    output, produce = {"shared": (SHARED, generate), "lifted": (LIFTED, learn),
                       "merged": (MERGED, merge), "sparse": (SPARSE, sparse)}[name]
    expected = report(name)["proof"]
    have = os.path.lexists(output)
    if have:
        check(output,expected["sha256"])
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        path = produce(Path(tmp)) if args.fresh or not have else output
        check(path,expected["sha256"])
        candidate = score(path,reverse=True)
        control = score(Path("build/fermat-pruned.50"),control=True)
        if candidate["programs"] != control["programs"] or candidate["proof"] != expected:
            raise ValueError("checker changed or different candidate proof")
        if not have:
            os.link(path,output)
        candidate["file"] = str(output)
        print(json.dumps(dict(control=control,candidate=candidate), indent=2))


if __name__ == "__main__":
    main()
