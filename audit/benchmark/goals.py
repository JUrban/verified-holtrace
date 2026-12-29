#!/usr/bin/env python3
"""Check an independent request against two exports, then cross-check FLT files."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def require(test, error):
    if not test:
        raise ValueError(error)


def cross_check(proof, suffix, total):
    print(f"Cross-checking {proof} plus suffix with holtrace-verify", file=sys.stderr, flush=True)
    with subprocess.Popen(["cat", proof, suffix], stdout=subprocess.PIPE) as stream:
        c = subprocess.run(["build/holtrace-20261122/holtrace-verify"], stdin=stream.stdout,
                           capture_output=True, text=True, check=True)
        require(stream.wait() == 0, "could not read augmented proof")
    require(f", {total} thms," in c.stderr, "unexpected reference claim count")
    return c.stderr.strip()


def measure(goals, proof, origin, tmp):
    print(f"Checking {proof}", file=sys.stderr, flush=True)
    ref = traces[str(proof)]
    require(digest(proof) == ref["trace_sha256"], f"unexpected input {proof}")
    goal_hash = digest(goals)
    suffix = tmp/(proof.name+".suffix")
    p = subprocess.run(["build/measure", "build/check", "--latency", "--show-task",
                        "--huge-pages", "--expect", "1", "--save-suffix", suffix, goals, proof],
                       capture_output=True, check=True)
    wall, _, user, system, rss = p.stderr.split()
    exact, verdict, hit = p.stdout.rstrip(b"\n").rsplit(b"\n", 2)
    n = ref["pins"]
    require(verdict == f"accepted 1 goal with {n} declaration checks".encode(), "verdict")
    label = "FERMAT_LAST_THEOREM" if proof.name == "fermat-sparse.50" else "REQUEST"
    match = re.fullmatch(rb'goal 1 at proof claim (\d+) "' + label.encode() + rb'"', hit)
    require(match and 1 <= int(match[1]) <= ref["claims"], "claim index")
    # Compare every displayed token with the stored 'holtrace-task show'
    # digest, including all three axioms and every required definition.
    summary = f"\n{n} pins, 0 unpinned goal or declaration dependencies, 0 unpinned axiom-only dependencies\n"
    shown = hashlib.sha256(exact+summary.encode()).hexdigest()
    require(shown == ref["exact_show_sha256"], "task display differs from task-files.json")
    require(digest(suffix) == previous[str(proof)]["suffix_sha256"], "changed suffix")
    return dict(goals_from=origin, goals_sha256=goal_hash, proof=str(proof),
                proof_sha256=ref["trace_sha256"], proof_claims=ref["claims"],
                matched_claim=int(match[1]), label=label, pins=n, exact_show_sha256=shown,
                exit=p.returncode, verdict=verdict.decode(), wall_s=float(wall),
                user_s=float(user), system_s=float(system), peak_rss_KiB=int(rss),
                suffix_bytes=suffix.stat().st_size, suffix_sha256=digest(suffix),
                holtrace_verify=cross_check(proof, suffix, ref["claims"]+3))


def coin(base, tmp):
    goals, proof = base/"coin-goals.50", base/"coin-proof.50"
    suffix = tmp/"coin.suffix"
    with proof.open("rb") as f:
        count = sum(line.startswith(b"t") for line in f)
    p = subprocess.run(["build/measure", "build/check", "--latency", "--show-task",
                        "--huge-pages", "--expect", "2", "--save-suffix", suffix, goals, proof],
                       capture_output=True, check=True)
    wall, _, user, system, rss = p.stderr.split()
    exact, verdict, first, second = p.stdout.rstrip(b"\n").rsplit(b"\n", 3)
    require(verdict == b"accepted 2 goals with 10 declaration checks", "coin verdict")
    require(first.endswith(b' "COIN_INJECTIVE"') and second.endswith(b' "COIN_EVAL"'), "coin labels")
    claims = [int(hit.split()[5]) for hit in (first, second)]
    require(1 <= claims[1] < claims[0] <= count, "coin claim order")
    lines = suffix.read_bytes().splitlines()
    require(sum(line.startswith(b"T") for line in lines) == 1, "expected one type renaming")
    total = count + sum(line.startswith(b"t") for line in lines)
    return dict(goals_from="tests/coin-goals.ml", goals_sha256=digest(goals), proof=str(proof),
                proof_sha256=digest(proof), proof_claims=count, pins=10, exit=p.returncode,
                verdict=verdict.decode(), matches=[first.decode(), second.decode()],
                task_display_sha256=hashlib.sha256(exact+b"\n").hexdigest(),
                wall_s=float(wall), user_s=float(user), system_s=float(system), peak_rss_KiB=int(rss),
                suffix_bytes=suffix.stat().st_size, suffix_sha256=digest(suffix),
                holtrace_verify=cross_check(proof, suffix, total))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--multi", action="store_true", help="include scripts/task-example.sh --multi")
    args = parser.parse_args()
    os.sched_setaffinity(0, {args.cpu})
    prior = json.loads(Path("benchmark/task-files.json").read_text())
    old = json.loads(Path("benchmark/goals.json").read_text())
    previous = {case["proof"]: case for case in old["results"]}
    traces = {case["trace"]: case for case in prior["results"]}
    base = Path("build/task-example")
    source = Path("build/flt.50")
    require(digest(source) == traces[str(source)]["trace_sha256"], "unexpected flt.50")
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        tmp = Path(tmp)
        image = tmp/"checker.image"
        subprocess.run(["objcopy", "-O", "binary", "-j", ".ht_start", "build/check", image],
                       check=True)
        require(digest(image) == prior["ht_start_sha256"]["holtrace-task"], "different image")
        goals = tmp/"fermat-goals.50"
        subprocess.run(["cp", "--reflink=auto", "-L", source, goals], check=True)
        # Last t is t@ followed only by /!FERMAT_LAST_THEOREM.
        with goals.open("ab") as out:
            out.write(b"X@\nt@\n")
        results = [measure(goals, Path("build/fermat-sparse.50"), "build/flt.50 + X@ t@", tmp)]
        for name in ("raw", "retained"):
            results.append(measure(base/"goals.50", base/f"{name}.50", "tests/goals.ml", tmp))
        if args.multi:
            results.append(coin(base, tmp))
        print(json.dumps(dict(revision=subprocess.check_output(
            ["git", "rev-parse", "HEAD"], text=True).strip(), cpu=args.cpu,
            method="One run per pair on a shared host after hashing. Includes both scans, "
                   "task construction, exact display, suffix and machine check. Huge pages requested.",
            ht_start_sha256=digest(image), results=results), indent=2))
