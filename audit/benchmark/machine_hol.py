"""Verify the transcript and timing of a fresh native HOL Light replay."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from run import digest


def read(report, prefix, log, cpu, compare):
    goal = prefix.with_suffix(".goal")
    # The published variants can be installed alongside each other.
    source = prefix.parent / Path(report["file"]).name
    data = log.with_suffix(".log").read_text()
    time = log.with_suffix(".time").read_text()
    theorem = report["theorem"]
    if digest(source) != report["source"] or digest(goal) != report["task"]["goal_sha256"]:
        raise ValueError("unrecognized replay inputs")
    program = "replay-compare" if compare else "replay"
    replay = f"build/self/{program} {source} {theorem} {goal}"
    if f'Command being timed: "{replay}"' not in time or "Exit status: 0" not in time:
        raise ValueError("incomplete replay")
    if data.count("HOL_REPLAY_BEGIN") != 1 or data.count("HOL_REPLAY_OK") != 1:
        raise ValueError("ambiguous transcript")
    counts = report["counts"]
    for k, label in (("terms","terms"),("types","types"),("claims","theorems"),
                     ("inferences","inferences"),("subsets","typedefs")):
        if not re.search(rf"^{label}: {counts[k]}(?: |$)", data, re.M):
            raise ValueError(f"{label} mismatch")
    if ("axioms: 3 = matching 3 + creating 0\n" not in data or
            "named thms: 1 = matching 0 + creating 1\n" not in data):
        raise ValueError("unexpected context")
    elapsed = re.search(r"Elapsed .*?: ([\d.:]+)\n", time)[1].split(":")
    wall = sum(float(n) * 60**i for i,n in enumerate(elapsed[::-1]))
    return dict(program=program, theorem=theorem, file=str(source), sha256=report["source"], cpu=cpu,
                goal_sha256=report["task"]["goal_sha256"], claims=counts["claims"],
                ocamlopt=subprocess.check_output(["ocamlopt", "-version"], text=True).strip(),
                fusion_sha256=digest("build/hol-light/fusion.ml"),
                upstream_restore_sha256=digest("build/holtrace-20261122/holtrace_restore.ml"),
                replay_cpu_s=float(re.search(rf"^HOL_REPLAY_OK {theorem} ([\d.]+)\n", data, re.M)[1]),
                wall_s=round(wall,2), user_s=float(re.search(r"User time \(seconds\): ([\d.]+)",time)[1]),
                sys_s=float(re.search(r"System time \(seconds\): ([\d.]+)",time)[1]),
                rss_kib=int(re.search(r"Maximum resident set size \(kbytes\): (\d+)",time)[1]),
                totals=re.findall(r"^(?:types|terms|theorems|inferences|axioms|typedefs|constants|named thms): .*",
                                  data.split("HOL_REPLAY_BEGIN\n")[-1], re.M))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("report", type=Path)
    cli.add_argument("prefix", type=Path)
    cli.add_argument("log", type=Path)
    cli.add_argument("cpu", type=int)
    cli.add_argument("--compare", action="store_true")
    args = cli.parse_args()
    print(json.dumps(read(json.loads(args.report.read_text()), args.prefix, args.log, args.cpu, args.compare), indent=2))
