"""Turn previously proved general sequents into native S instructions."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from shortening import sha, check_pruned, check_native
from subsume import report, produce as subsume


def produce(task, tmp):
    fixed = Path(__file__).with_name(f"subsume-{task}.json")
    base = json.loads(fixed.read_text())
    if task == "prime":
        prev = tmp/"previous"
        prev.mkdir()
        if subsume(task, prev) != base:
            raise ValueError("unexpected subsumption report")
        src, target = prev/"pruned", "ONE_OR_PRIME"
    else:
        src, target = Path("build/fermat-subsumed.50"), "FERMAT_LAST_THEOREM"
    if sha(src) != base["after"]["sha256"]:
        raise ValueError(f"unrecognized input {src}")
    raw, out = tmp/"rewritten", tmp/"pruned"
    data = json.loads(subprocess.check_output(
        ["build/sequents", src, "--instances", raw]))
    if task == "prime":
        check_native(raw, task)
    result = check_pruned(raw, out, task, target)
    if os.getenv("KEEP") == "1":
        os.link(out, f"build/{task}-instances.50")
    return report(task, src, data, result)


if __name__ == "__main__":
    if sys.argv[1:] not in (["prime"], ["fermat"]):
        raise SystemExit("use prime or fermat")
    with tempfile.TemporaryDirectory(dir="build") as directory:
        print(json.dumps(produce(sys.argv[1], Path(directory)), indent=2))
