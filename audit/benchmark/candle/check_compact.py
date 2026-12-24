"""Rebuild the task from typed terms returned by Candle kernel calls."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from machine_task import digest, read, require


def source(name):
    require(name == "", "unexpected source label")
    return "Candle"


def compare(raw, prefix):
    meta = json.loads(prefix.with_suffix(".json").read_text())
    ops, updates, roots, live, (target, goal) = read(raw, source)
    index = {x:i+1 for i, x in enumerate(sorted(live))}
    require(ops == meta["operators"] and len(index) == meta["pins"], "unexpected signature")
    require(sorted(index[n] for n in roots) == meta["roots"], "different dependencies of the statement")
    require(target == prefix.with_suffix(".goal").read_bytes(), "unexpected goal")
    with prefix.with_suffix(".task").open("rb") as task:
        def vector(code):
            require(task.read(8) == struct.pack("<Q", len(code)//2) and task.read(len(code)) == code,
                    "different task vector")

        require(task.read(16) == struct.pack("<8sQ", b"HTTASK01", len(index)), "invalid task")
        vector(goal)
        for i, pin in zip(sorted(live), meta["required"], strict=True):
            entry = updates[i]
            require(pin["symbols"] == entry.symbols and pin["pin"] == index[i] and
                    pin["typed_sha256"] == digest(entry.term) and
                    pin["uses"] == [index[d] for d in entry.uses], f"different pin {index[i]}")
            vector(entry.code)
        require(not task.read(1), "trailing task bytes")
        task.seek(0)
        sha = hashlib.file_digest(task, "sha256").hexdigest()
        require(sha == meta["task_sha256"], "unexpected task")
    with raw.open("rb") as f:
        return dict(pins=len(index), subsets=len(ops)-1, constants=len(updates)-len(ops)+1,
                    task_sha256=sha, context_sha256=hashlib.file_digest(f, "sha256").hexdigest())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("raw", type=Path)
    cli.add_argument("prefix", type=Path)
    args = cli.parse_args()
    print(json.dumps(compare(args.raw, args.prefix), indent=2))
