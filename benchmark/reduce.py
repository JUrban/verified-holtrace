"""Reproduce the native Fermat reductions, resuming from pinned local files."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from shortening import sha, prepare, transform, check_pruned, check_native
from align import place


def stages(task, target):
    """Follow a single chain. The prime subsumption control starts from prime.50."""
    def load(name):
        return json.loads(Path(__file__).with_name(f"{name}-{task}.json").read_text())

    if target == "atoms-partitioned":
        chain = stages(task, "atoms")
        previous = chain[-1][2]
        layout = load("partition-atoms")
        if (layout["source"] != previous["sha256"] or layout["image"] != chain[-1][1]["image"]
                or layout["after"]["claims"] != previous["claims"]
                or layout["after"]["terms"] != previous["terms"] + layout["before"]["pads"]):
            raise ValueError("wrong input, checker or counts for term placement")
        return chain + [(target, layout, layout["after"])]

    original = load("shortening")
    chain = []
    digest = original["source"]
    if task == "fermat" or target == "shortened":
        chain.append(("shortened", original, original["combined"]))
        digest = original["combined"]["sha256"]
    if target != "shortened":
        steps = ("subsume", "instances", "closed", "lambda", "atoms", "data")
        if task == "prime" and target in ("atoms","data"):
            steps = (target,)
        for step in steps:
            report = load(step)
            if report["image"] != original["image"] or report["source"] != digest:
                raise ValueError(f"{step} has the wrong checker or input")
            name = "subsumed" if step == "subsume" else step
            chain.append((name, report, report["after"]))
            digest = report["after"]["sha256"]
            if name == target:
                break
    if not chain or chain[-1][0] != target:
        raise ValueError(f"unknown stage {target}")
    return chain


def rewrite(task, src, folder, name, report, retained=None):
    if name == "atoms-partitioned":
        # Padding is part of the layout. Running the pruner again would undo it.
        actual = place(task, src, folder, "--partition", report["source"], folder/"proof")
        if actual != report:
            raise ValueError("unexpected term placement")
        return actual["after"]

    raw = folder/"raw"
    if name == "shortened":
        simple, reps, stats, changes = prepare(task, src, folder)
        switches = transform(raw, "build/redirect", simple, reps)
        if (stats != report["sequents"] or changes != report["rewrites"]
                or switches["redirected"] != report["combined"]["redirected"]):
            raise ValueError("unexpected sharing or reflexivity statistics")
    else:
        mode = "subsume" if name == "subsumed" else name
        stats = json.loads(subprocess.check_output(["build/sequents", src, "--"+mode, raw]))
        if stats != report["before"]:
            raise ValueError(f"unexpected {mode} statistics")
    goal = "FERMAT_LAST_THEOREM" if task == "fermat" else "ONE_OR_PRIME"
    return check_pruned(raw, folder/"proof", task, goal, retained)


def reproduce(task, target, dest, maps=None):
    chain = stages(task, target)
    image = sha(Path("build/verified-holtrace.image"))
    if image != chain[0][1]["image"] or sha(Path("build/archive.image")) != image:
        raise ValueError("unrecognized checker")
    src = Path("build/prime.50" if task == "prime" else "build/fermat-pruned.50")
    start = 0
    # A cached digest identifies a reproducible input. It never suffices
    # for success, even on a restart with the final proof already present.
    for i in reversed(range(len(chain))) if maps is None else ():
        name, _, expected = chain[i]
        candidate = dest/f"{task}-{name}.50"
        if os.path.lexists(candidate):
            if candidate.is_symlink() or not candidate.is_file() or sha(candidate) != expected["sha256"]:
                raise ValueError(f"unrecognized existing file {candidate}")
            src, start = candidate, i+1
            break
    if not start and sha(src) != chain[0][1]["source"]:
        raise ValueError(f"wrong input {src}")
    if start == len(chain):
        actual = check_native(src, task)
        if actual != {k:v for k,v in expected.items() if k != "redirected"}:
            raise ValueError(f"unexpected verdict for {src}")
    for name, report, expected in chain[start:]:
        print(f"Producing {name} from {src}", file=sys.stderr, flush=True)
        with tempfile.TemporaryDirectory(dir=dest) as tmp:
            folder = Path(tmp)
            retained = maps/(name+".map") if maps is not None else None
            actual = rewrite(task, src, folder, name, report, retained)
            if actual != {k:v for k,v in expected.items() if k != "redirected"}:
                raise ValueError(f"unexpected output for {name}")
            src = dest/f"{task}-{name}.50"
            os.link(folder/"proof", src)
    return dict(file=str(src), image=image, **actual)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", default="atoms",
                        choices=("shortened","subsumed","instances","closed","lambda","atoms","data",
                                 "atoms-partitioned"))
    args = parser.parse_args()
    print(json.dumps(reproduce("fermat", args.through, Path("build")), indent=2))
