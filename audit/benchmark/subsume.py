"""Reduce assumptions on a checked native proof. Verify the re-pruned file."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

from shortening import sha, check_pruned, check_native


def report(task, src, data, result):
    return dict(task=task, source=sha(src),
                image=sha(Path("build/verified-holtrace.image")),
                before=data, after=result)


def produce(task, tmp):
    fixed = Path(__file__).with_name(f"shortening-{task}.json")
    base = json.loads(fixed.read_text())
    if task == "prime":
        src = Path("build/prime.50")
        digest, target = base["source"], "ONE_OR_PRIME"
    else:
        src = Path("build/fermat-shortened.50")
        digest, target = base["combined"]["sha256"], "FERMAT_LAST_THEOREM"
    if sha(src) != digest:
        raise ValueError(f"unrecognized input {src}")
    raw, out = tmp/"rewritten", tmp/"pruned"
    data = json.loads(subprocess.check_output(
        ["build/sequents", src, "--subsume", raw]))
    if task == "prime":
        check_native(raw, task)
    result = check_pruned(raw, out, task, target)
    if os.getenv("KEEP") == "1":
        os.link(out, f"build/{task}-subsumed.50")
    return report(task, src, data, result)


if __name__ == "__main__":
    if sys.argv[1:] not in (["prime"], ["fermat"]):
        raise SystemExit("use prime or fermat")
    with tempfile.TemporaryDirectory(dir="build") as directory:
        print(json.dumps(produce(sys.argv[1], Path(directory)), indent=2))
