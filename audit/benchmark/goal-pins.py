#!/usr/bin/env python3
"""Regressions for cross-session definition pins and unused axiom symbols."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from goals import cross_check, digest, require

PATH = "PATH_CONNECTED_IMP_CONNECTED"
# Through the t@ of this Multivariate theorem, inclusive. Positions count
# claims from one. The source certificates have pruned the original label.
CUTS = {
    "flt": (160_600_240, 5_561_114, "?1122993"),
    "fermat-sparse": (146_609_493, 4_405_551, "?1123036"),
}


def prefix(tmp, name, request):
    size, claims, _ = CUTS[name]
    with Path(f"build/{name}.50").open("rb") as src:
        data = src.read(size)
    require(data.endswith(b"\nt@\n") and data.count(b"\nt") == claims, "wrong cut")
    path = tmp/(name + ("-goals.50" if request else "-proof.50"))
    with path.open("wb") as out:
        out.write(data)
        if request:
            out.write(b"X@\nt@\n")
        out.write(f"/!{PATH}\n".encode())
    return path


def verify(tmp, goals, proof, claims, pins, label, generated=None):
    n = int(bool(label))
    suffix = tmp/(goals.name + ".suffix")
    output = subprocess.check_output(["build/check", "--expect", str(n), "--show-task",
                                      "--save-suffix", suffix, goals, proof])
    lines = output.decode().splitlines()
    verdict = lines[-1-n]
    require(verdict == f"accepted {n} goal{'s' if not n else ''} with {pins} declaration "
                       f"check{'s' if pins != 1 else ''}", verdict)
    task = lines[:-1-n]
    require(sum(line.startswith("pin ") for line in task) == pins, "pin count")
    result = dict(goals=goals.name, goals_sha256=digest(goals), proof=proof.name,
                  proof_sha256=digest(proof), proof_bytes=proof.stat().st_size,
                  proof_claims=claims, verdict=verdict,
                  display_sha256=hashlib.sha256(("\n".join(task)+"\n").encode()).hexdigest(),
                  suffix_bytes=suffix.stat().st_size, suffix_sha256=digest(suffix))
    if label:
        require(lines[-1] == f'goal 1 at proof claim {claims} "{label}"', "unexpected match")
        # A separate extraction from the proof must agree on every displayed
        # token, including the axiom vectors and every annotated type in pins.
        path = tmp/(proof.name+".task")
        subprocess.run(["build/holtrace-task", "propose", proof, "-o", path],
                       check=True, stdout=subprocess.DEVNULL)
        shown = subprocess.check_output(["build/holtrace-task", "show", path], text=True)
        require(shown.splitlines()[:-1] == task, "task differs from proof proposal")
        result.update(match=lines[-1], matches_proposal=True, task_sha256=digest(path))
        if generated:
            last = task[-1]
            require(last.startswith("pin 121 constant path_connected ") and
                    set(re.findall(r'\(tv "(\?\d+)"\)', last)) == {generated}, "wrong pin")
            pretty = subprocess.check_output(["build/holtrace-task", "show", "--infix", path],
                                             text=True).splitlines()[1]
            require(pretty.endswith("((path_connected s) ==> (connected s)))"), "wrong theorem")
            result.update(pin_121_generated_type=generated, reading_aid=pretty)
        else:
            require(task[0] == 'goal (c "T" bool)' and task[4].startswith("pin 1 constant T "),
                    "wrong TRUTH goal or pin")
    result["holtrace_verify"] = cross_check(proof, suffix, claims + (3 if n else 1))
    return result


def replay(tmp):
    prior = json.loads(Path("benchmark/task-files.json").read_text())
    known = {row["trace"]: row["trace_sha256"] for row in prior["results"]}
    lib = Path("build/hol_lib.50")
    raw = Path("build/task-example/raw.50")
    hashes = {}
    for path in [lib, raw, *(Path(f"build/{name}.50") for name in CUTS)]:
        hashes[str(path)] = digest(path)
        require(hashes[str(path)] == known[str(path)], f"wrong source {path}")
    image = tmp/"checker.image"
    subprocess.run(["objcopy", "-O", "binary", "-j", ".ht_start", "build/check", image],
                   check=True)
    require(digest(image) == prior["ht_start_sha256"]["holtrace-task"], "different image")
    results = []
    for source, target in [("flt", "fermat-sparse"), ("fermat-sparse", "flt")]:
        _, claims, name = CUTS[target]
        results.append(verify(tmp, prefix(tmp, source, True), prefix(tmp, target, False),
                              claims, 121, PATH, name))
    proof = tmp/"truth.50"
    with lib.open("rb") as src, proof.open("wb") as out:
        subprocess.run(["build/holtrace-20261122/holtrace-prune", "TRUTH"],
                       stdin=src, stdout=out, check=True)
    goals = tmp/"truth-goals.50"
    goals.write_bytes(raw.read_bytes() + b"X9\nt9\n/!TRUTH\n")
    results.append(verify(tmp, goals, proof, 8, 1, "TRUTH"))
    results.append(verify(tmp, raw, proof, 8, 0, None))
    return dict(revision=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                ht_start_sha256=digest(image), source_sha256=hashes, results=results)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir="build") as directory:
        print(json.dumps(replay(Path(directory)), indent=2))
