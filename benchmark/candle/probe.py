"""Time a fresh single-core Candle REPL using kernel exports on pinned traces."""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

fixtures = {
    "prime": ("build/prime.50", "dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631",
              [359399, 597, 176338, 91068, 6, 327, 3], 1536),
    "pruned": ("build/first-pruned.50", "989aaf962b959927b5eed1f53d8d40410d3fbaa0673643be7503284b94ac3104",
               [26422747, 72433, 12852049, 6739925, 25, 18413, 3], 10240),
    "segment": ("build/flt/run/seg.0001.50", "6147c56886dc2c4e376439a2e3bc34c2627550adb8805aaf9686fbccae4e3529",
                [42552965, 97531, 20114456, 11161282, 25, 18413, 3], 16384),
}
name = sys.argv[1]
base = Path(__file__).parent
machine = name in ("pinned-frame", "machine", "machine-deep")
target = None
if machine:
    evidence = json.loads((base.parent / (name + ".json")).read_text())
    goal = Path("build/self") / ("machine.goal" if name != "pinned-frame" else "test-framer/task.goal")
    target = goal.read_bytes()
    if hashlib.sha256(target).hexdigest() != evidence["task"]["goal_sha256"]:
        raise ValueError("unexpected machine goal")
    counts = [evidence["counts"][k] for k in ("lines","types","terms","claims","subsets")]
    fixtures[name] = (evidence["file"], evidence["source"], counts+[1,3],
                      131072 if name != "pinned-frame" else 4096)
elif name == "framer":
    framer = json.loads((base.parent / "framer.json").read_text())
    target = Path("build/framer.sexp").read_bytes()
    if hashlib.sha256(target).hexdigest() != "cb5396c20a0ea816f6e407017f9397875ee5180c68fa8d7272b591df466b13bd":
        raise ValueError("unexpected framer goal")
    fixtures[name] = ("build/frame-identity.50", framer["source"], framer["counts"][:7], 16384)
src, expected, totals, heap = fixtures[name]
smaller = int(os.environ.get("CANDLE_HEAP_MIB", str(heap)))
if not 0 < smaller <= heap:
    raise ValueError(f"heap must be in 1..{heap} MiB for {name}")
suffix = "" if smaller == heap else f"-{smaller}"
heap = smaller
cpu = int(os.environ.get("CPU", "18"))
command = (base / "boot.ml").read_bytes()
if target is not None:
    command += ("let framer = " + json.dumps(target.decode("ascii")) + ";;\n").encode()
    sizes = " ".join(str(int(x)) for x in totals[1:4])
    probe = (base / "framer.ml").read_bytes().replace(b"FRAMER_SIZES", sizes.encode())
    if machine:
        probe = probe.replace(b"../frame-identity.50", os.path.relpath(src, "build/candle").encode())
        probe = probe.replace(b"HT_FRAME_SUBROUTINE", evidence["theorem"].encode())
    command += probe
else:
    command += (base / (name + ".ml")).read_bytes()
with open(src, "rb") as f:
    h = hashlib.sha256()
    for b in iter(lambda: f.read(1 << 20), b""):
        h.update(b)
if h.hexdigest() != expected:
    raise ValueError(f"unrecognized trace {src}")
env = dict(os.environ, CML_HEAP_SIZE=str(heap), CML_STACK_SIZE="128")
os.sched_setaffinity(0, {cpu})
limit = (heap + 4096) * 1024**2
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
log = Path("build") / ("candle-" + name + suffix + ".log")
start = time.monotonic()
begin = done = counts = differences = None
with log.open("wb") as out, subprocess.Popen(
        ["./candle.sh"], cwd="build/candle", env=env, stdin=subprocess.PIPE,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
    p.stdin.write(command)
    p.stdin.close()
    for raw in p.stdout:
        msg = raw.lstrip(b"# ").strip()
        if msg == b"BEGIN_REPLAY":
            begin = time.monotonic()
        if msg == b"REPLAY_OK":
            done = time.monotonic()
        if msg.startswith(b"COUNTS "):
            counts = list(map(int, msg.split()[1:]))
        if msg.startswith(b"DIFFERENCES "):
            differences = list(map(int, msg.split()[1:]))
        out.write(raw)
        if msg == b"BEGIN_REPLAY" or msg == b"REPLAY_OK":
            out.flush()
    code = p.wait()
wall = time.monotonic() - start
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
report = log.read_bytes()
if (code or counts != totals or not differences or not begin or not done or
        b"EXCEPTION:" in report or b"ERROR:" in report or b"EXPORT_OK" not in report or
        b"(Sequent " not in report or report.count(b"(NewAxiom") != 3):
    raise SystemExit(f"probe failed, inspect {log}")
extra = {}
if target is not None:
    from check_export import check_export
    selected = check_export(report, target)
    Path(f"build/candle-{name}.sexp").write_bytes(selected)
    if machine:
        with Path("build/candle/candle/build/cake").open("rb") as f:
            extra = dict(goal_sha256=hashlib.sha256(target).hexdigest(),
                         exported_sha256=hashlib.sha256(selected).hexdigest(),
                         cake_sha256=hashlib.file_digest(f, "sha256").hexdigest())
print(json.dumps(dict(trace=src, sha256=expected, cpu=cpu, heap_mib=heap, stack_mib=128,
    startup_s=round(begin-start,6), replay_s=round(done-begin,6), wall_s=round(wall,6),
    user_s=usage.ru_utime, system_s=usage.ru_stime, peak_kib=usage.ru_maxrss,
    lines=counts[0], theorems=counts[3], order_only=differences[0],
    other_hyp_changes=differences[1], conclusion_alpha=differences[2], **extra)))
