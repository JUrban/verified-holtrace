"""Pinned definitions and separation between constants and variables."""
from hashlib import sha256
from pathlib import Path
import random
import subprocess
import sys


def run(data, goal, ok):
    cmd = ["build/opaque-test", goal] if goal else ["build/mono"]
    result = subprocess.run(cmd, input=data, capture_output=True, timeout=10)
    msg = b"accepted test goal\n" if goal else b"accepted MONO_EXISTS\n"
    want = (0, msg) if ok else (100, b"")
    assert (result.returncode, result.stdout) == want and not result.stderr, (
        data[-220:], goal, ok, result)


def replace(data, old, new):
    assert data.count(old) == 1, old
    return data.replace(old, new)


if sys.argv[1:] == ["--prex"]:
    data = Path("build/ferm-pre-x.50").read_bytes()
    assert sha256(data).hexdigest() == "fb637fe02adb187ad34142c9cd9be40f92a3be680cbd0d201343b540fe03e0cf"
    def prex(payload, success=False):
        result = subprocess.run(["build/prex"], input=payload, capture_output=True, timeout=10)
        want = (0, b"accepted pre-X goal\n") if success else (100, b"")
        assert (result.returncode, result.stdout) == want and not result.stderr, result

    unique = Path("build/exists-unique.50").read_bytes()
    assert data.startswith(unique)
    assert sha256(unique).hexdigest() == "b19166ed5bfa4274051b1cb96a455833716f5c38c528d3d1014282f7b7e21160"

    def exists_unique(payload, success=False):
        result = subprocess.run(["build/exists-unique"], input=payload, capture_output=True, timeout=10)
        want = (0, b"accepted EXISTS_UNIQUE\n") if success else (100, b"")
        assert (result.returncode, result.stdout) == want and not result.stderr, result

    exists_unique(unique, True)
    exists_unique(data)
    prex(unique)
    exists_unique(unique.removesuffix(b"P!@\nt@\n"))
    exists_unique(unique[:-1])
    exists_unique(replace(unique, b"C!_FALSITY_\n", b"C!T\n"))
    exists_unique(replace(unique, b"C!?!\n", b"C!?!\nC!T\n"))
    print("PASS: EXISTS_UNIQUE goal, wrong cut, truncation and shadowed name")
    prex(data, True)
    run(data, None, False)
    prex(Path("build/mono-exists.50").read_bytes())
    prex(replace(data, b"C!_FALSITY_\n", b"C!_FALSITZ_\n"))
    prex(data[:data.rindex(b"\nt") + 1])
    prex(data[:-1])
    prex(data[:data.rindex(b"\nt") + len(b"\nt!\n")], True)
    with Path("build/flt/run/seg.0001.50").open("rb") as f:
        f.seek(len(data))
        axiom = f.readline()
    assert axiom.startswith(b"X")
    prex(data + axiom)
    print("PASS: Fermat prefix, final statement, wrong context, truncation and first X")
    sys.exit(0)

if sys.argv[1:] == ["--core"]:
    data = Path("build/mono-exists.50").read_bytes()
    assert sha256(data).hexdigest() == "2b962f90cda08c8ad3d54ffd585199c260b8a7c1d1d4334884c1f0ae777605c2"
    assert data.endswith(b"P!@\nt@\n/!MONO_EXISTS\n")
    run(data, None, True)
    # The target is independent of the export name. The last theorem matters.
    run(data.removesuffix(b"/!MONO_EXISTS\n"), None, True)
    run(data.removesuffix(b"P!@\nt@\n/!MONO_EXISTS\n"), None, False)
    run(data + b"R!\n", None, False)
    run(data + b"X!\n", None, False)
    run(data + b"/!MONO_EXISTS\n", None, False)
    run(replace(data, b"C!?\n", b"C!!\n"), None, False)
    run(replace(data, b"C!?!\n", b"C!?!\nC!?!\n"), None, False)
    run(replace(data, b"C!F\n", b"C!F\nc0 missing\n"), None, False)
    # A renamed binder can still give a valid definition, but these pins are exact.
    run(data.replace(b"d%p\n", b"d%z\n", 1), None, False)
    print("PASS: MONO_EXISTS prefix, goal, context and extension mutations")
    sys.exit(0)

assert len(sys.argv) == 1
for goal in ("truth", "conj", "omitted"):
    data = Path("tests", goal + ".50").read_bytes()
    run(data, goal, True)
    run(data, None, False)
    run(data, "truth" if goal != "truth" else "omitted", False)
    for old, new in [
        (b"C!T\n", b"C!F\n"), (b"C!T\n", b"C!TT\n"),
        (b"C!T\n", b"C!T\nC!T\n"), (b"C!T\n", b"c%T\nC!T\n"),
        (b"C!T\n", b"R!\nC!T\n"), (b"C!T\n", b"C@T\n"),
        (b"e%^!\n", b"e%^$\n"), (b"d#T\n", b"d#Z\n"),
    ]:
        run(replace(data, old, new), goal, False)
    for i in range(len(data)):
        if data[i:i+1] == b"/" or (i and data[i-1:i] == b"\n"):
            continue  # Some complete prefixes are proofs of the same target.
        run(data[:i], goal, False)

omitted = Path("tests/omitted.50").read_bytes()
run(omitted + b"S!1#\nt!\n", "omitted", True)
run(omitted + b"d%T\n", "omitted", True)
run(omitted + b"c%T\n", "omitted", True)
for suffix in (b"S!##\nt!\n", b"S!1#11##\nt!\n", b"f$##\n",
               b"c%F\n", b"c!T\n", b"F#!\nt!\n", b"c%==\n", b"c%@=\n"):
    run(omitted + suffix, "omitted", False)
truth = Path("tests/truth.50").read_bytes()
for suffix in (b"t!!", b"t@", b"t1", b"t", b"t^!"):
    run(truth.replace(b"t!\n", suffix + b"\n", 1), "truth", False)
# Every changed final declaration name must fail, even after a valid prefix.
rng = random.Random(19085)
conj = Path("tests/conj.50").read_bytes()
for _ in range(60):
    name = bytes(rng.randrange(32, 127) for _ in range(rng.randrange(12)))
    if name != b"/\\":
        run(replace(conj, b"C!/\\\n", b"C!" + name + b"\n"), "conj", False)
print("PASS: pinned x86 contexts, omitted definition claim, exact claims and namespace checks")
