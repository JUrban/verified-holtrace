"""Try earlier type-polymorphic statements without changing either checker."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
from shortening import sha, check_native, check_pruned
from subsume import report


def produce(task, folder):
    if task == "prime":
        src = Path("build/prime.50")
        digest = "dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631"
        goal = "ONE_OR_PRIME"
    else:
        src = Path("build/fermat-closed.50")
        digest = json.loads(Path("benchmark/closed-fermat.json").read_text())["after"]["sha256"]
        goal = "FERMAT_LAST_THEOREM"
    if sha(src) != digest:
        raise ValueError(f"unrecognized input {src}")
    raw, out = folder/"rewritten", folder/"pruned"
    data = json.loads(subprocess.check_output(["build/sequents", src, "--poly", raw]))
    if task == "prime":
        check_native(raw, task)
    status = check_pruned(raw, out, task, goal)
    if os.getenv("KEEP") == "1":
        os.link(out, f"build/{task}-poly.50")
    return report(task, src, data, status)


if __name__ == "__main__":
    if len(sys.argv)!=2 or sys.argv[1] not in ("prime", "fermat"):
        raise SystemExit("use prime or fermat")
    with tempfile.TemporaryDirectory(dir="build") as directory:
        print(json.dumps(produce(sys.argv[1], Path(directory)), indent=2))
