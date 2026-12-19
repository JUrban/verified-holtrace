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


def report(stage):
    return json.loads(Path(__file__).with_name(f"challenge-{stage}.json").read_text())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--lift", action="store_true")
    args = parser.parse_args()
    output = LIFTED if args.lift else SHARED
    produce = learn if args.lift else generate
    expected = report("lifted" if args.lift else "shared")["proof"]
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
