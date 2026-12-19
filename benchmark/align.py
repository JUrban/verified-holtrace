"""Recheck the native trace after separating variable IDs from the marker."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
from shortening import sha, transform, check_native
from subsume import report


def produce(task, folder, flag, source="closed"):
    if task == "prime":
        src = Path("build/prime.50")
        digest = "dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631"
    else:
        src = Path(f"build/fermat-{source}.50")
        digest = json.loads(Path(f"benchmark/{source}-fermat.json").read_text())["after"]["sha256"]
    out = folder/"aligned"
    result = place(task, src, folder, flag, digest, out)
    if task == "fermat" and os.getenv("KEEP") == "1":
        name = {None:"aligned", "--opaque":"separated", "--partition":"partitioned"}[flag]
        if source == "atoms":
            name = "atoms-"+name
        os.link(out, f"build/fermat-{name}.50")
    return result


def place(task, src, folder, flag, digest, out):
    """Check that the control is byte-identical, then check the new proof."""
    if sha(src) != digest:
        raise ValueError(f"unrecognized input {src}")
    control = folder/"packed"
    flags = [flag] if flag else []
    original = transform(control, "build/align", src, "--pack-only", *flags)
    if sha(control) != digest:
        raise ValueError("the control packing changed the input")
    data = transform(out, "build/align", src, *flags)
    if (original["claims"] != data["claims"] or original["terms"]+data["pads"] != data["terms"]
            or not (data["conflicts"] <= data["pads"] <= data["conflicts"]*3)
            or (flag != "--partition" and data["conflicts"] != data["pads"]) or original["variables"] != data["variables"]):
        raise ValueError("inconsistent alignment report")
    result = check_native(out, task)
    if task == "prime":
        # Pruning the unused variable declarations must reconstruct the
        # pruned form of the same original proof, byte for byte.
        for f in (src, out):
            with f.open("rb") as source:
                packed = subprocess.check_output(["build/holtrace-20261122/holtrace-prune",
                                                  "ONE_OR_PRIME"], stdin=source)
            if f == src:
                canonical = packed
            elif packed != canonical:
                raise ValueError("alignment changed the pruned proof")
    return report(task, src, data, result)


if __name__ == "__main__":
    if sys.argv[1:] == ["fermat", "--partition-atoms"]:
        flag, source = "--partition", "atoms"
    elif len(sys.argv)>=2 and sys.argv[1] in ("prime", "fermat") and sys.argv[2:] in ([], ["--opaque"], ["--partition"]):
        flag, source = sys.argv[2] if sys.argv[2:] else None, "closed"
    else:
        raise SystemExit("use (prime | fermat) [--opaque | --partition] or fermat --partition-atoms")
    with tempfile.TemporaryDirectory(dir="build") as directory:
        print(json.dumps(produce(sys.argv[1], Path(directory), flag, source), indent=2))
