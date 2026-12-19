#!/usr/bin/env python3
"""Measure successful primitive calls during a separate, instrumented replay."""
from pathlib import Path
import json
import re
import shutil
import subprocess
import tempfile

from wide import once


RULES = dict(REFL=1, TRANS=2, MK_COMB=1, ABS=2, BETA=1, ASSUME=1,
             EQ_MP=2, DEDUCT_ANTISYM_RULE=2, INST_TYPE=2, INST=2,
             new_axiom=1, new_basic_definition=1, new_basic_type_definition=3)


def instrumentation():
    # Shadow the functions after basics.ml at the same point as the exporter.
    # Record the result only after the underlying kernel call has returned.
    code = [f"let ht_counts = Array.make {len(RULES)} 0;;",
            "let ht_count i x = ht_counts.(i) <- ht_counts.(i) + 1; x;;",
            'let ht_measure s = Printf.printf "HT_COUNTS %s %s\\n%!" s',
            ' (String.concat " " (map string_of_int (Array.to_list ht_counts)));;']
    for i, (name, arity) in enumerate(RULES.items()):
        args = " ".join("xyz"[:arity])
        code.append(f"let {name} {args} = ht_count {i} ({name} {args});;")
    return "\n".join(code) + "\n"


def mark(path, name, before=""):
    text = path.read_text()
    report = f'\nht_measure "{name}";;\n'
    if before:
        once(path, before, report + before)
    else:
        path.write_text(text + report)


def main():
    src = Path(__file__).resolve().parents[1]
    build = src/"build"
    root = Path(tempfile.mkdtemp(prefix="count-", dir=build))
    print(root, flush=True)
    for name in ("scripts", "proof", "src", "tests", "benchmark"):
        shutil.copytree(src/name, root/name)
    shutil.copy(src/"Makefile", root)
    out = root/"build"
    out.mkdir()
    for name in ("local", "holtrace-20261122", "prime.50"):
        (out/name).symlink_to(build/name)
    subprocess.run(["cp", "-R", "--reflink=auto", build/"s2n-bignum", out], check=True)
    hol = out/"hol-light"
    subprocess.run(["cp", "-R", "--reflink=auto", str((build/"hol-light").resolve()), hol],
                   check=True)
    once(hol/"hol.sh", "export HOLLIGHT_DIR="+str((build/"hol-light").resolve()),
         'export HOLLIGHT_DIR="$(cd "$(dirname "$0")" && pwd -P)"')
    (hol/"ht_counts.ml").write_text(instrumentation())
    once(hol/"hol_lib.ml", 'loads "nets.ml";;', 'loads "ht_counts.ml";;\nloads "nets.ml";;')
    mark(hol/"hol_lib.ml", "core")
    mark(out/"s2n-bignum/x86/proofs/base.ml", "x86")
    # These two marks bound frame.ml excluding its dependency load.
    mark(root/"proof/frame.ml", "before_frame", "let ht_frame_mc =")
    mark(root/"proof/frame.ml", "before_subroutine", "let HT_FRAME_SUBROUTINE =")
    mark(root/"proof/frame.ml", "after_frame")
    mark(root/"proof/typed_assembly.ml", "task", "let ht_typed_layout =")
    mark(root/"proof/startup_machine.ml", "start_task", "let HT_START_MACHINE =")
    mark(root/"proof/startup_model.ml", "end")
    with (out/"make.log").open("w") as log:
        subprocess.run(["make", "prove-checker"], cwd=root, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
    trace, = out.glob("wide28-*/build/typed*.log")
    counts = {}
    for line in trace.read_text(errors="replace").splitlines():
        m = re.fullmatch(r'HT_COUNTS (\w+) ([\d ]+)', line)
        if m:
            if m[1] in counts:
                raise ValueError(f"duplicate stage {m[1]}")
            counts[m[1]] = dict(zip(RULES, map(int, m[2].split()), strict=True))
    stages = ["core", "x86", "before_frame", "before_subroutine", "after_frame",
              "task", "start_task", "end"]
    if list(counts) != stages:
        raise ValueError(f"unexpected order of stages {list(counts)}")
    output = build/"proof-counts.json"
    output.write_text(json.dumps(counts, indent=2)+"\n")
    for stage, stats in counts.items():
        print(stage, sum(stats.values()))


if __name__ == "__main__":
    main()
