"""Check four real-arithmetic results.

Needs make reference and make holtrace-goals. The archive numbers and labels
are cross-checks of the examples. The checker only needs the original files.
With --stock, use the larger goals file exported from tests/real-requests.ml
in a separate session. --current changes the HOL Light revision, including
the binding names. --one keeps the context for all four requests but
prunes the proof to the first one. Otherwise rebuild the two extracted
specifications.
"""
from hashlib import file_digest
import os
from pathlib import Path
import subprocess
import sys
import tempfile

os.chdir(Path(__file__).resolve().parents[1])
exe = "build/holtrace-goals"
short = Path("tests/real-prime-goals.50")
full = Path("tests/real-goals.50")


def check(goals, proof, *options, count, reason=b"", mode="--stream"):
    result = subprocess.run([exe, mode, "--diagnose", "--expect", str(count),
                             *options, goals, proof], capture_output=True, timeout=300)
    code, output = (100, b"") if reason else (0, f"accepted {count} requests\n".encode())
    if (result.returncode, result.stdout) != (code, output) or reason not in result.stderr:
        raise AssertionError(result)
    print(proof.name, goals.name, (reason or output).decode().strip(), flush=True)


def identify(goals, proof, count, hints):
    labels = [x[2:].removeprefix(b"REQUEST_") for x in goals.read_bytes().splitlines()
              if x.startswith((b"/!WITNESS_", b"/!REAL_", b"/!REQUEST_REAL_"))]
    assert len(labels) == count
    with proof.open("rb") as f:
        print(file_digest(f, "sha256").hexdigest(), proof)
        f.seek(0)
        positions = {}
        claims = 0
        for line in f:
            if line.startswith(b"t"):
                claims += 1
            elif line.startswith(b"A"):
                assert b"!]" in line
                positions[b"WITNESS_"+line.split(b"]")[1]] = claims
            elif line.startswith(b"/!REAL_"):
                positions[line[2:-1]] = claims
                if line[2:-1] == labels[-1]:
                    break
    data = hints.read_bytes()
    size = int.from_bytes(data[16:24], "little")
    assert data[:8] == b"HTECHO01" and 0 < size < len(data)
    appendix = data[-size:]
    copies = [line for line in appendix.splitlines() if line.startswith(b"S")]
    # Definition spelling suggestions use a# markers after the answers.
    assert len(copies) == count
    for name, copy in zip(labels, copies):
        number = 1+int(copy[1:], 32)
        assert positions[name] == number, (name, positions[name], number)
        print(name.decode(), number)
    return data, appendix, copies


def independent(current):
    spec = Path("tests/real-current.50" if current else "tests/real-requests.50")
    proof = Path("build/hol_lib.50")
    with spec.open("rb") as f:
        print(file_digest(f, "sha256").hexdigest(), spec)
    with tempfile.TemporaryDirectory(dir="build") as directory:
        hints = Path(directory, "stock.hints")
        check(spec, proof, "--save-hints", hints, count=4)
        data, appendix, copies = identify(spec, proof, 4, hints)
        if current:
            suggestions = appendix.splitlines().count(b"a#")
            assert suggestions == 24
            print("Declaration spelling suggestions", suggestions, flush=True)
        swaps = [row for row in appendix.splitlines() if row.startswith(b'a%')]
        assert sorted(swaps) == [b'a%5-B', b'a%6-C', b'a%7-D']
        print("Operator swaps", *[row.decode() for row in swaps], flush=True)
        for flag, limit, reason in [("--mib", "1", b"exhausted the arena"),
                                    ("--ticks", "0", b"exhausted the instruction budget")]:
            check(spec, proof, "--hints", hints, flag, limit, count=4, reason=reason)
        # Both selected claims have the right type numbering. Use the
        # wrong theorem for the last answer without changing any swap.
        old, new = copies[3]+b"\n", copies[2]+b"\n"
        assert len(old) == len(new) and appendix.count(old) == 1
        hints.write_bytes(data[:-len(appendix)] + appendix.replace(old, new))
        print("Point REAL_ABS_POS at REAL_MUL_SYM", flush=True)
        check(spec, proof, "--hints", hints, count=4, reason=b"proof or appendix rejected")


def only_addition():
    # Keep the whole context, including constants specific to the later
    # requests. Stock pruning of the proof removes those declarations.
    spec = Path("tests/real-requests.50")
    end = b"/!REQUEST_REAL_ADD_SYM\n"
    prefix, marker, _ = spec.read_bytes().partition(end)
    assert marker
    with tempfile.TemporaryDirectory(dir="build") as directory:
        goals = Path(directory, "ask-add.50")
        proof = Path(directory, "real-add.50")
        hints = Path(directory, "one.hints")
        goals.write_bytes(prefix+marker)
        with open("build/hol_lib.50", "rb") as src, proof.open("wb") as out:
            subprocess.run(["build/holtrace-20261122/holtrace-prune", "REAL_ADD_SYM"],
                           stdin=src, stdout=out, check=True)
        for path in (goals, proof):
            with path.open("rb") as f:
                print(path.name, path.stat().st_size, file_digest(f, "sha256").hexdigest())
        absent = {b"C!COND", b"C!real_mul", b"C!real_abs"}
        assert absent <= set(goals.read_bytes().splitlines())
        assert all(row[2:] not in proof.read_bytes() for row in absent)
        print("General mode", flush=True)
        check(goals, proof, "--mib", "8192", "--ticks", "100000000000", count=1, mode="--general")
        print("Streaming mode", flush=True)
        check(goals, proof, "--save-hints", hints, count=1)
        # Reuse the one-answer proposal with all four requests. Check
        # rejection in the reader, without relying on search or --expect.
        check(spec, proof, "--hints", hints, count=1, reason=b"before either VM limit")


if sys.argv[1:] == ["--one"]:
    only_addition()
    sys.exit(0)
if sys.argv[1:] in (["--stock"], ["--current"]):
    independent(sys.argv[1] == "--current")
    sys.exit(0)
if sys.argv[1:]:
    raise SystemExit("usage: python3 tests/goals-reals.py [--stock|--current|--one]")

for spec, source in [(short, "prime"), (full, "hol_lib")]:
    assert spec.read_bytes() == subprocess.check_output(
        [sys.executable, "scripts/real-goals.py", source])
    with spec.open("rb") as f:
        print(file_digest(f, "sha256").hexdigest(), spec)

with tempfile.TemporaryDirectory(dir="build") as directory:
    for name in ["prime", "hol_lib", "multi"]:
        spec, count = (short, 9) if name == "prime" else (full, 15)
        proof = Path("build", name+".50")
        hints = Path(directory, name+".hints")
        check(spec, proof, "--save-hints", hints, count=count)
        data, appendix, copies = identify(spec, proof, count, hints)
        if name == "prime":
            # Point the last copy at a different theorem. Keep the index
            # width, request names and proposed terms intact.
            check(spec, proof, "--hints", hints, count=count)
            old, new = copies[count-1]+b"\n", copies[count-2]+b"\n"
            assert len(old) == len(new) and appendix.count(old) == 1
            hints.write_bytes(data[:-len(appendix)] + appendix.replace(old, new))
            print("Point REAL_ABS_POS at REAL_MUL_SYM", flush=True)
            check(spec, proof, "--hints", hints, count=count, reason=b"proof or appendix rejected")
        if name == "hol_lib":
            # hol_lib introduces six additional types before nadd.
            print("Use the prime numbering with hol_lib", flush=True)
            hints.unlink()
            check(short, proof, "--save-hints", hints, count=9)
            data, appendix, _ = identify(short, proof, 9, hints)
            assert b'a%7-D\n' in appendix
            hints.write_bytes(data[:-len(appendix)] + appendix.replace(b'a%7-D', b'a%7-C', 1))
            print("Point real at hreal", flush=True)
            check(short, proof, "--hints", hints, count=9, reason=b"before either VM limit")
