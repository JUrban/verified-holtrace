#!/usr/bin/env python3
"""Feed stock pruner output to the streaming goals engine, without editing it."""
import argparse
from hashlib import file_digest
import os
from pathlib import Path
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--fermat", action="store_true", help="also read the published sparse proof")
parser.add_argument("--stock-fermat", type=Path, help="also check this stock-pruned Fermat file")
args = parser.parse_args()
exe = Path("build/holtrace-goals-intro")
pruner = Path("build/holtrace-20261122/holtrace-prune")


def identify(label, path):
    with path.open("rb") as f:
        digest = file_digest(f, "sha256").hexdigest()
    print(label, path.stat().st_size, digest, flush=True)


def check(name, count, goals, proof, *options):
    print("\n" + name, "--stream --expect", count, *options, flush=True)
    identify("goals", goals)
    identify("proof", proof)
    command = [exe, "--stream", "--expect", str(count), *options, goals, proof]
    with tempfile.TemporaryFile() as output:
        start = time.perf_counter()
        proc = subprocess.Popen(command, stdout=output)
        _, status, usage = os.wait4(proc.pid, 0)
        elapsed = time.perf_counter() - start
        proc.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        verdict = output.read()
    if proc.returncode or verdict != f"accepted {count} requests\n".encode():
        raise RuntimeError((command, proc.returncode, verdict))
    print(verdict.decode().strip(), f"in {elapsed:.3f} s, peak RSS {usage.ru_maxrss} KiB", flush=True)


def prune(source, *theorems):
    result = tmp/(theorems[0]+".50")
    print("\nholtrace-prune", *theorems, "<", source, flush=True)
    with open(source, "rb") as src, result.open("wb") as out:
        subprocess.run([pruner, *theorems], stdin=src, stdout=out, check=True)
    return result


print("Linux CPU affinity", sorted(os.sched_getaffinity(0)))
print("File sizes in bytes and SHA-256. One run each, hashes read before timing.")
identify("engine", Path("build/intro.image"))
identify("stream VM source", Path("src/intro.inc"))
with tempfile.TemporaryDirectory(dir="build") as directory:
    tmp = Path(directory)
    header = tmp/"header.50"
    header.write_bytes(b"HOLTrace 1\n")
    check("INFINITY_AX", 0, header, prune("build/hol_lib.50", "INFINITY_AX"))
    for name, count, gs, ps in [
        ("MONO_EXISTS", 1, "mono-goals", "mono-proof"),
        ("PACK_REFLEXIVE", 1, "pack-goals", "pack-pruned"),
        ("COIN_INJECTIVE COIN_EVAL", 2, "requests-coin-goals", "requests-coin-proof"),
    ]:
        check(name, count, Path("tests/"+gs+".50"), Path("tests/"+ps+".50"))
    prime = prune("build/prime.50", "ONE_OR_PRIME")
    check("Two early requests in ONE_OR_PRIME", 2, Path("tests/goals.50"), prime)
    reals = prune("build/hol_lib.50", "REAL_ADD_SYM", "REAL_ADD_LID", "REAL_MUL_SYM", "REAL_ABS_POS")
    for gs in ("real-requests", "real-current"):
        check(gs, 4, Path("tests/"+gs+".50"), reals)
    goal = Path("tests/fermat-goals.50")
    if args.stock_fermat:
        check("Stock Fermat", 1, goal, args.stock_fermat, "--huge-pages")
    if args.fermat:
        both = tmp/"two.50"
        both.write_bytes(goal.read_bytes()+b"b0bool\nc!T\nX!\nt!\n")
        check("Published Fermat and T", 2, both, Path("build/fermat-sparse.50"), "--huge-pages")
