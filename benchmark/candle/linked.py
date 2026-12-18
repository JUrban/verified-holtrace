"""Replay a pinned prefix in one Candle session. Never read a theorem from a log."""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

base = Path(__file__).parent
manifest = Path(sys.argv[1])
segments = json.loads(manifest.read_text())["segments"]
heap = int(os.environ.get("CANDLE_HEAP_MIB", "20480"))
cpu = int(os.environ.get("CPU", "17"))
if not (segments and 1024 <= heap <= 24576):
    raise ValueError("need a nonempty prefix and a heap of 1024..24576 MiB")

os.sched_setaffinity(0, {cpu})
files = []
for k, row in enumerate(segments, 1):
    name = f"seg.{k:04d}.50"
    path = Path("build/flt/run") / name
    with path.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    if name != row["file"] or digest != row["sha256"] or "c" not in row:
        raise ValueError(f"unrecognized segment {k}")
    sizes = [row["trace"][key] for key in ("types", "terms", "thms", "named")]
    if not all(type(n) is int and 0 <= n < 100_000_000 for n in sizes):
        raise ValueError(f"bad allocation sizes for segment {k}")
    files.append(f'("../flt/run/{name}",' + ",".join(map(str, sizes)) + ")")

command = (base / "boot.ml").read_text() + """
#use "../../benchmark/candle/link.ml";;
let linked () =
  let result = replay_segments [""" + ";".join(files) + """] in
  Kernel.print_thm result;
  print_endline "PREFIX_EXPORTED";;
linked ();;
"""
env = dict(os.environ, CML_HEAP_SIZE=str(heap), CML_STACK_SIZE="128")
limit = (heap + 4096) * 1024**2
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
log = Path("build/candle-linked.log")
start = time.monotonic()
rows = []
begin = counts = differences = None
with log.open("wb") as out, subprocess.Popen(
        ["./candle.sh"], cwd="build/candle", env=env, stdin=subprocess.PIPE,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
    p.stdin.write(command.encode())
    p.stdin.close()
    for raw in p.stdout:
        msg = raw.lstrip(b"# ").strip()
        out.write(raw)
        if msg.startswith(b"START_CUT "):
            if begin or int(msg.split()[1]) != len(rows)+1:
                raise ValueError("unexpected segment")
            begin = time.monotonic()
            out.flush()
        if msg.startswith(b"COUNTS "):
            counts = list(map(int, msg.split()[1:]))
        if msg.startswith(b"DIFFERENCES "):
            differences = list(map(int, msg.split()[1:]))
        if msg.startswith(b"LINKED_CUT "):
            k, names, imports, defs, types = map(int, msg.split()[1:])
            ref = segments[len(rows)]
            tr = ref["trace"]
            expected = [ref["c"]["lines"], tr["types"], tr["terms"], tr["thms"],
                        ref["c"]["typedefs"], tr["named"], 3]
            if not (k == len(rows)+1 and names == tr["named"] and counts == expected
                    and begin and differences):
                raise ValueError(f"bad replay counts {k}, got {counts}, expected {expected}")
            if "replay" in ref:
                r = ref["replay"]
                if [imports, names, defs, types*2] != [r["answered"], r["names"],
                                                        r["definitions"], r["typedef_thms"]]:
                    raise ValueError(f"disagreement with HOL session on cut {k}")
            row = dict(file=ref["file"], sha256=ref["sha256"], claims=tr["thms"],
                       exports=names, imports=imports, axioms=3, definitions=defs,
                       type_definitions=types, order_only=differences[0],
                       other_hyp_changes=differences[1], conclusion_alpha=differences[2],
                       replay_s=round(time.monotonic()-begin, 6))
            rows.append(row)
            print(row, file=sys.stderr, flush=True)
            out.flush()
            begin = counts = differences = None
    status = p.wait()
wall = time.monotonic() - start
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
report = log.read_bytes()
if (status or len(rows) != len(files) or b"PREFIX_EXPORTED" not in report or
        b"ERROR:" in report or b"EXCEPTION:" in report or b"(Sequent " not in report or
        report.count(b"(NewAxiom") != 3):
    raise SystemExit(f"linked replay incomplete, inspect {log}")
print(json.dumps(dict(scope="unverified Candle replay of a closed prefix", cpu=cpu,
                      heap_mib=heap, stack_mib=128, wall_s=round(wall, 6),
                      peak_kib=usage.ru_maxrss, segments=rows), indent=2))
