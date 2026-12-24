"""Time native FLT proofs on the fixed checker, with huge-page coverage."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

from challenge import X, programs
from run import digest, machine, run
from shared_proof import MERGED, check, report, repack

LAYOUTS = {
    "palette": "ca049bf37cf0ea06a9619d8fe924d012d3047e92d30f297e1185dbee65300a8e",
    "sparse": "edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac",
}


def prepare(version):
    path = Path(f"build/fermat-{version}.50")
    if version in LAYOUTS:
        expected = LAYOUTS[version]
        if not path.exists():
            check(MERGED,report("merged")["proof"]["sha256"])
            with tempfile.TemporaryDirectory(dir="build") as temp:
                out = Path(temp)/"proof"
                repack(MERGED,out,"--"+version)
                check(out,expected)
                path.hardlink_to(out)
    else:
        expected = report(version)["proof"]["sha256"]
    check(path,expected)
    return dict(path=str(path),sha256=expected,samples=[])


def measure(baseline,huge):
    host = machine()
    tools = programs()
    other = "norms" if baseline else "palette"
    order = ["sparse",other,other,"sparse"] * (2 if baseline else 1)
    results = {version:prepare(version) for version in (other,"sparse")}
    for version in order:
        data = results[version]
        verdict, sample = run(X,data["path"],True,faults=True,target="fermat",
                              huge_pages=huge,sample_pages=True,sample_delay=24)
        data["samples"].append(sample)
        data["verdict"] = verdict
        print(version,sample,file=sys.stderr,flush=True)
    for data in results.values():
        if digest(data["path"]) != data["sha256"]:
            raise ValueError("proof changed during measurement")
    if tools != programs():
        raise ValueError("program changed during measurement")
    return dict(**host,programs=tools,order=order,page_advice=huge,results=results)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--baseline",action="store_true",help="compare against the norm proof")
    cli.add_argument("--plain",action="store_true",help="omit page advice on both files")
    args = cli.parse_args()
    print(json.dumps(measure(args.baseline,not args.plain),indent=2))
