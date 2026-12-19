"""Specialize earlier statements using type or atomic term substitutions."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
from shortening import sha, check_native, check_pruned
from subsume import report


def produce(task, folder, method="poly"):
    if task == "prime":
        src = Path("build/prime.50")
        digest = "dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631"
        goal = "ONE_OR_PRIME"
    else:
        prior = {"poly":"closed", "atoms":"lambda", "data":"atoms"}[method]
        src = Path(f"build/fermat-{prior}.50")
        digest = json.loads(Path(f"benchmark/{prior}-fermat.json").read_text())["after"]["sha256"]
        goal = "FERMAT_LAST_THEOREM"
    if sha(src) != digest:
        raise ValueError(f"unrecognized input {src}")
    raw, out = folder/"rewritten", folder/"pruned"
    data = json.loads(subprocess.check_output(["build/sequents", src, "--"+method, raw]))
    if task == "prime":
        check_native(raw, task)
    status = check_pruned(raw, out, task, goal)
    if os.getenv("KEEP") == "1":
        os.link(out, f"build/{task}-{method}.50")
    return report(task, src, data, status)


if __name__ == "__main__":
    if len(sys.argv)<2 or sys.argv[1] not in ("prime", "fermat") or sys.argv[2:] not in ([], ["--atoms"], ["--data"]):
        raise SystemExit("use (prime | fermat) [--atoms | --data]")
    with tempfile.TemporaryDirectory(dir="build") as directory:
        print(json.dumps(produce(sys.argv[1], Path(directory), sys.argv[2][2:] if sys.argv[2:] else "poly"), indent=2))
