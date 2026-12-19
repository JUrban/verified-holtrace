"""Turn previously proved general sequents into native S instructions."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from shortening import sha, check_pruned, check_native
from subsume import report, produce as subsume


def produce(task, tmp, closed=False, keep=False):
    previous = "instances" if closed else "subsume"
    fixed = Path(__file__).with_name(f"{previous}-{task}.json")
    base = json.loads(fixed.read_text())
    if task == "prime":
        prev = tmp/"previous"
        prev.mkdir()
        result = produce(task, prev) if closed else subsume(task, prev)
        if result != base:
            raise ValueError(f"unexpected {previous} report")
        src, target = prev/"pruned", "ONE_OR_PRIME"
    else:
        source = "instances" if closed else "subsumed"
        src, target = Path(f"build/fermat-{source}.50"), "FERMAT_LAST_THEOREM"
    if sha(src) != base["after"]["sha256"]:
        raise ValueError(f"unrecognized input {src}")
    raw, out = tmp/"rewritten", tmp/"pruned"
    data = json.loads(subprocess.check_output(
        ["build/sequents", src, "--closed" if closed else "--instances", raw]))
    if task == "prime":
        check_native(raw, task)
    result = check_pruned(raw, out, task, target)
    if keep:
        name = "closed" if closed else "instances"
        os.link(out, f"build/{task}-{name}.50")
    return report(task, src, data, result)


if __name__ == "__main__":
    if len(sys.argv)<2 or sys.argv[1] not in ("prime", "fermat") or sys.argv[2:] not in ([], ["--closed"]):
        raise SystemExit("use (prime | fermat) [--closed]")
    with tempfile.TemporaryDirectory(dir="build") as directory:
        result = produce(sys.argv[1], Path(directory), bool(sys.argv[2:]), os.getenv("KEEP") == "1")
        print(json.dumps(result, indent=2))
