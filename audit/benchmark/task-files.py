#!/usr/bin/env python3
"""Replay file tasks and record evidence. Run at repository root on Linux."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile


cases = {
    "prime": "prime.50",
    "hol_lib": "hol_lib.50",
    "multi": "multi.50",
    "fermat-sparse": "fermat-sparse.50",
    "flt": "flt.50",
    "self": "self/machine-pruned.50",
    "self-deep": "self-deep/machine-pruned.50",
    "stock": "task-example/raw.50",
    "retained": "task-example/retained.50",
}
images = {
    "holtrace-task": "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f",
    "holtrace-task-deep": "f07f130415120878937e38c1dde33c5f4f29f7956b6c633ca33ad3d466775b99",
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def tokens(name):
    for row in Path(f"tests/{name}.tokens").read_text().splitlines():
        words = list(map(int, row.split()))
        yield struct.pack(f"<Q{len(words)}H", len(words), *words)


def identify(case, task, task_hash, work):
    """Check independent data where it exists. No inference from display names."""
    if case.startswith("self"):
        directory = Path("benchmark/self") / ("deep" if case == "self-deep" else "")
        expected = json.loads((directory/"machine.json").read_text())["task_sha256"]
        require(task_hash == expected, "different machine-proof task")
        source = Path("build", case, "machine.task")
        subprocess.run(["cmp", source, task], check=True)
        return "all vectors match recorded machine task"
    if case in ("fermat-sparse", "flt"):
        goal = list(tokens("typed"))[2]
        pins = list(tokens("anchors"))
        expected = b"HTTASK01"+struct.pack("<Q", len(pins))+goal+b"".join(pins)
        require(task.read_bytes() == expected, "different Fermat task")
        return "all vectors match typed.tokens and anchors.tokens"
    if case in ("prime", "multi"):
        goal = list(tokens("typed"))[1] if case == "prime" else next(tokens("multi"))
        require(task.read_bytes()[16:].startswith(goal), "different library goal")
        return "goal matches HOL Light vector, pins proposed"
    if case == "retained":
        subprocess.run(["cmp", work/"stock.task", task], check=True)
        return "all vectors match raw export proposal"
    return "proposed only"


def measure(exe, work, case):
    proof = Path("build", cases[case])
    task = work/(case+".task")
    print(f"Checking {proof}", file=sys.stderr, flush=True)
    source_hash = digest(proof)
    msg = subprocess.check_output([exe, "propose", proof, "-o", task], text=True)
    counts = re.match(r"proposed (\d+) pins from (\d+) claims\.", msg)
    require(counts, "unexpected proposal report")
    pins, claims = map(int, counts.groups())
    task_hash = digest(task)
    identification = identify(case, task, task_hash, work)
    shown = work/"exact.txt"
    with shown.open("wb") as out:
        subprocess.run([exe, "show", task], stdout=out, check=True)
    with shown.open("rb") as f:
        goal = f.readline()
    require(goal.startswith(b"goal "), "missing goal")
    # Repeat against the same approved task for the retained proof.
    approved = work/"stock.task" if case == "retained" else task
    p = subprocess.run(["build/measure", exe, "--latency", "check", "--task", approved, proof],
                       capture_output=True, check=True)
    wall, _, user, system, rss = p.stderr.split()
    verdict = f"accepted task with {pins} declaration checks"
    require(p.stdout == verdict.encode()+b"\npermitted axioms: eta, choice, infinity\n"+goal,
            "check and show disagree")
    return dict(trace=str(proof), trace_sha256=source_hash, bytes=proof.stat().st_size,
                claims=claims, pins=pins, task_sha256=task_hash, exact_show_sha256=digest(shown),
                comparison=identification, executable=exe.name, check_exit=p.returncode,
                verdict=verdict, wall_s=float(wall), user_s=float(user), system_s=float(system),
                peak_rss_KiB=int(rss))


def ordinary_prune(exe, work):
    """The ordinary pruner can omit a t for a definition it retains."""
    proof = Path("build/task-example/pruned.50")
    task = work/"stock.task"
    proposal = subprocess.run([exe, "propose", proof, "-o", work/"ordinary.task"],
                              capture_output=True, text=True)
    check = subprocess.run([exe, "check", "--task", task, proof], capture_output=True, text=True)
    require(proposal.returncode == 2 and "missing C or D claim for constant BIT0" in proposal.stderr,
            "unexpected ordinary prune proposal")
    require(check.returncode == 100 and not check.stdout and "constant BIT0" in check.stderr,
            "unexpected ordinary prune check")
    return dict(trace=str(proof), trace_sha256=digest(proof), bytes=proof.stat().st_size,
                task_sha256=digest(task), propose_exit=proposal.returncode,
                propose=proposal.stderr.strip(), check_exit=check.returncode,
                check=check.stderr.splitlines()[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="default all of "+", ".join(cases))
    selected = parser.parse_args().cases or list(cases)
    if set(selected)-cases.keys() or len(set(selected)) != len(selected):
        parser.error("unknown or repeated case")
    if "retained" in selected and "stock" not in selected:
        selected.append("stock")
    cpus = sorted(os.sched_getaffinity(0))
    model = next(s.split(":", 1)[1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
                 if s.startswith("model name"))
    report = dict(revision=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                  cpu=cpus[0] if len(cpus) == 1 else "unpinned", model=model,
                  method="One check per file after hashing, proposal and exact show. "
                         "No page advice. Shared host. No timing comparison.",
                  ht_start_sha256={}, results=[])
    with tempfile.TemporaryDirectory(dir="build") as directory:
        work = Path(directory)
        for case in cases:
            if case not in selected:
                continue
            exe = Path("build/holtrace-task"+("-deep" if case.startswith("self") else ""))
            if exe.name not in report["ht_start_sha256"]:
                image = work/"section"
                subprocess.run(["objcopy", "-O", "binary", "-j", ".ht_start", exe, image], check=True)
                actual = digest(image)
                require(actual == images[exe.name], "unexpected checker image")
                report["ht_start_sha256"][exe.name] = actual
            report["results"].append(measure(exe, work, case))
            if case == "retained":
                report["ordinary_prune_control"] = ordinary_prune(exe, work)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
