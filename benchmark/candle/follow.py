"""Follow closed, C-checked FLT cuts in one unverified Candle kernel session."""
import argparse
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base.parent))
from segments import complete_lines, require, snapshot
from candle.check_export import check_export

run = Path("build/flt/run")
log = Path("build/candle-follow.log")
progress = Path("build/candle-progress.json")


def validate(rows, refs):
    require(len(rows) <= len(refs), "manifest shrank")
    for row, ref in zip(rows, refs):
        require(row["sha256"] == ref["sha256"], "completed input changed")
        if "replay" in ref:
            r = ref["replay"]
            require([row["imports"], row["exports"], row["definitions"], 2*row["type_definitions"]]
                    == [r["answered"], r["names"], r["definitions"], r["typedef_thms"]],
                    f"HOL Light disagreement on {row['file']}")


def inputs(rows):
    # Snapshot all hashes when new cuts become available. Wait without
    # rereading gigabytes of closed input between manifest updates.
    while True:
        k = len(rows)+1
        while not any(line.startswith(f"CHECK {k} ") for line in complete_lines(run/"ccheck.txt")):
            time.sleep(15)
        refs = snapshot(run, None)["segments"]
        validate(rows, refs)
        for ref in refs[k-1:]:
            if "c" not in ref:
                break
            yield ref, ref.get("cut") == "last"


def send(p, command):
    p.stdin.write((command+"\n").encode())
    p.stdin.flush()


def next_cut(p, out, ref, number, final):
    tr = ref["trace"]
    sizes = [tr[key] for key in ("types", "terms", "thms", "named")]
    require(all(type(n) is int and 0 <= n < 100_000_000 for n in sizes), "invalid capacity")
    require(ref["file"] == f"seg.{number:04d}.50", "unexpected filename")
    target = "Some flt_target" if final else "None"
    send(p, f'submit ("../flt/run/{ref["file"]}",' + ",".join(map(str, sizes)) + f',{target});;')
    start = counts = diff = None
    for raw in p.stdout:
        out.write(raw)
        msg = raw.lstrip(b"# ").strip()
        require(not msg.startswith((b"ERROR:", b"EXCEPTION:")), f"Candle error on {number}")
        if msg.startswith(b"START_CUT "):
            require(not start and int(msg.split()[1]) == number, "unexpected cut")
            out.flush()
            start = time.monotonic()
        if msg.startswith(b"COUNTS "):
            counts = list(map(int, msg.split()[1:]))
        if msg.startswith(b"DIFFERENCES "):
            diff = list(map(int, msg.split()[1:]))
        if msg.startswith(b"LINKED_CUT "):
            k, names, imports, defs, types = map(int, msg.split()[1:])
            expected = [ref["c"]["lines"], *sizes[:3], ref["c"]["typedefs"], sizes[3]+int(final), 3]
            require(k == number and names == sizes[3] and counts == expected and start and diff,
                    f"count mismatch at {number}: {counts} vs {expected}")
            out.flush()
            return dict(file=ref["file"], sha256=ref["sha256"], claims=tr["thms"],
                        exports=names, imports=imports, axioms=3, definitions=defs,
                        type_definitions=types, order_only=diff[0], other_hyp_changes=diff[1],
                        conclusion_alpha=diff[2], replay_s=round(time.monotonic()-start, 6))
    raise RuntimeError(f"session ended during segment {number}")


def follow(limit):
    cpu = int(os.environ.get("CPU", "17"))
    heap = int(os.environ.get("CANDLE_HEAP_MIB", "20480"))
    require(1024 <= heap <= 24576 and limit >= 0, "invalid heap or prefix size")
    os.sched_setaffinity(0, {cpu})
    env = dict(os.environ, CML_HEAP_SIZE=str(heap), CML_STACK_SIZE="128")
    cap = (heap+4096)*1024**2
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    command = (base/"boot.ml").read_text() + """
#use "../../benchmark/candle/flt.ml";;
#use "../../benchmark/candle/link.ml";;
let step = start_segments ();;
let recent = ref (REFL (mk_var ("dummy",bool_ty)));;
let submit args = recent := step args;;
"""
    rows = []
    summary = dict(scope="unverified Candle replay in progress", cpu=cpu, heap_mib=heap,
                   stack_mib=128, segments=rows)
    progress.write_text(json.dumps(summary, indent=2)+"\n")
    with log.open("wb") as out, subprocess.Popen(
            ["./candle.sh"], cwd="build/candle", env=env, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
        try:
            send(p, command)
            for ref, final in inputs(rows):
                row = next_cut(p, out, ref, len(rows)+1, final)
                rows.append(row)
                validate([row], [ref])
                print(json.dumps(row), file=sys.stderr, flush=True)
                temp = progress.with_suffix(".tmp")
                temp.write_text(json.dumps(summary, indent=2)+"\n")
                temp.replace(progress)
                if final or len(rows) == limit:
                    break
            send(p, 'Kernel.print_thm (!recent); print_endline "FOLLOW_EXPORTED";;')
            p.stdin.close()
            for raw in p.stdout:
                out.write(raw)
            require(p.wait() == 0, "Candle process failure")
        finally:
            if p.poll() is None:
                p.kill()
    text = log.read_bytes()
    require(b"FOLLOW_EXPORTED" in text and b"(Sequent " in text and
            text.count(b"(NewAxiom") == 3 and b"ERROR:" not in text and b"EXCEPTION:" not in text,
            "missing export, unexpected context or Candle error")
    if final:
        check_export(text)
    validate(rows, snapshot(run, None)["segments"])
    summary.update(scope="unverified Candle replay of " + ("FLT" if final else "a closed prefix"),
                   peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                   target="FERMAT_LAST_THEOREM" if final else None)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limit", type=int, default=0, help="stop after this many cuts, zero follows to last")
    follow(cli.parse_args().limit)
