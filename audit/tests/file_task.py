"""Black-box tests of the file launcher, independent of HOL Light and setup."""
import argparse
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")

parser = argparse.ArgumentParser()
parser.add_argument("--binary", default="build/holtrace-task")
parser.add_argument("--library", action="store_true", help="also check prime, multi and the published Fermat file")
args = parser.parse_args()


def run(*argv, status=0, error=""):
    p = subprocess.run([args.binary, *argv], capture_output=True, text=True, timeout=300)
    assert p.returncode == status and error in p.stderr, (argv, p.returncode, p.stderr[:500])
    if status:
        assert "accepted task" not in p.stdout
    return p.stdout


def encode(*rows):
    return b"HTTASK01" + struct.pack("<Q", len(rows)-1) + b"".join(
        struct.pack(f"<Q{len(v)}H", len(v), *v) for v in rows)


def fixture(name):
    return [list(map(int, row.split())) for row in Path(f"tests/{name}.tokens").read_text().splitlines()]


def propose(trace, out):
    assert "No proof checked" in run("propose", trace, "-o", out)


def check(task, trace, *flags, **kwargs):
    return run("check", "--task", task, *flags, trace, **kwargs)


truth = Path("tests/truth.50")
conj = Path("tests/conj.50")
box = Path("tests/box.50")

# Independent encoding of T and its definition.
T = [512, 99, 340, 516]
p = [512, 118, 368, 516]
identity = [515] + p + p
eq = [514, 514, 513, 516]
rhs = [514, 514, 513, 518, 516, 516] + identity * 2
pin = eq + T + rhs
with TemporaryDirectory() as tmp:
    root = Path(tmp)
    target = root/"truth.task"
    trace = root/"input.50"
    other = root/"other.task"
    propose(truth, target)
    run("propose", conj, "-o", target, status=111, error="File exists")
    assert target.read_bytes() == encode(T, pin)
    shown = run("show", target)
    assert shown.startswith('goal (c "T" bool)\n')
    assert all(f"axiom {name} " in shown for name in ("eta", "choice", "infinity"))
    assert 'pin 1 constant T ' in shown and '(lambda (v "p" bool) (v "p" bool))' in shown
    aid = run("show", "--infix", target)
    assert aid.startswith("Reading aid only.") and "\ngoal T\n" in aid
    assert r"pin 1 constant T (T = ((\p:bool. p) = (\p:bool. p)))" in aid
    assert run("show", target) == shown
    assert "accepted task with 1 declaration" in check(target, truth)
    propose(conj, other)
    assert "accepted task with 2 declaration" in check(other, conj)
    check(target, conj, status=2, error="missing pin for axiom dependency")
    other.write_bytes(encode(eq + T + T, pin))
    check(other, truth, status=100, error="last claim differs from task goal")
    other.write_bytes(encode(T, eq + T + eq + rhs * 2))
    check(other, truth, status=100, error="next pin 1, constant T")
    other.write_bytes(encode(T))
    check(other, truth, status=2, error="missing declaration pins")
    assert "--allow-unpinned" in check(other, truth, "--allow-unpinned", error="unpinned dependency")
    assert "unpinned dependency: constant T" in run("show", other)
    run("propose", box, "-o", root/"open.task", status=2, error="free variable r")
    trace.write_bytes(truth.read_bytes().replace(b"t!\nR&", b"R&", 1))
    run("propose", trace, "-o", root/"missing.task", status=2, error="scripts/task-prune.py")

    # Give the box trace a closed final theorem, pack = pack.
    trace.write_bytes(box.read_bytes() + b"R5\nb2 6 0fun\nb2 6!fun\nc!=\ne@!5\ne0!5\nt!\n")
    pack = root/"pack.task"
    propose(trace, pack)
    assert "pin 1 type#3 " in run("show", pack)
    assert "type#3" in check(pack, trace)
    raw = pack.read_bytes()
    # A trace label is only a hint. Rename the non-reserved type without
    # changing its number, conversion functions or defining predicate.
    renamed = root/"renamed.task"
    original = trace.read_bytes()
    trace.write_bytes(original.replace(b"box", b'other"name'))
    labels = run("propose", "--type-names", trace, "-o", renamed)
    assert r'untrusted trace name: type#3 = "other\"name"' in labels
    assert renamed.read_bytes() == raw
    assert "other" not in run("show", renamed)
    assert "goal (pack = pack)" in run("show", "--infix", renamed)
    assert "accepted task" in check(pack, trace)
    trace.write_bytes(original)
    # Corrupt the second bijection law while keeping the goal unchanged.
    assert struct.unpack_from("<H", raw, len(raw)-12)[0] == 256+ord("r")
    other.write_bytes(raw[:-12] + struct.pack("<H", 256+ord("s")) + raw[-10:])
    check(other, trace, status=2, error="same variable r")

    data = target.read_bytes()
    overflow = b"\xff"*8
    for bad in [data[1:], data[:12], data[:-1], data+b"x", data[:8]+overflow+data[16:],
                data[:16]+overflow+data[24:], encode([]), encode([65535]), encode(T+T),
                encode(T, T), encode(T, pin, pin), encode(T, eq+T+T), encode(p), encode(identity),
                encode([514]+T+T), encode([514, 513, 516]+identity), encode([515]+T+T),
                encode([512, 99, 266, 516]), encode([512, 99, 340, 519]),
                encode([512, 99, 340]+[518, 516]*260+[516]),
                # Open p:bool within a binder for p:A.
                encode([514, 514, 513, 518, 517, 321, 516]+([515]+p[:-1]+[517, 321]+p)*2)]:
        other.write_bytes(bad)
        check(other, truth, "--allow-unpinned", status=2)

    for change, message in [(b"R&\nR&", "one inference per claim"),
                            (b"X!", "outside the fixed")]:
        trace.write_bytes(truth.read_bytes().replace(b"R&", change, 1))
        check(target, trace, status=100, error=message)
        run("propose", trace, "-o", root/"invalid.task", status=2, error=message)
    trace.write_bytes(truth.read_bytes().rstrip())
    check(target, trace, status=100, error="ending in LF")
    trace.write_bytes(b"HOLTrace 1\nR!\nt-VVVVVVVVVVVVVVVVVV\n")
    run("propose", trace, "-o", root/"invalid.task", status=2, error="overflow")
    print("PASS: typed tasks, goal, C/D pins, missing dependencies, malformed vectors and diagnostics")

    # Cross the old launcher limits with valid, dependency-light inputs.
    header, body = truth.read_text().split("\n", 1)
    block = body.split("R&\n", 1)[0]
    trace.write_text(header+"\n"+"".join(block.replace("T", f"T{i}") for i in range(8193)))
    many = root/"many.task"
    propose(trace, many)
    assert "accepted task with 1 declaration" in check(many, trace)
    prefix = box.read_text().split("\n", 1)[1].split("D!\n", 1)[0]
    witness = prefix.split("A#", 1)[0]
    trace.write_text(header+"\n"+"".join(prefix.replace("box", f"box{i}").replace("pack", f"pack{i}")
                                         for i in range(129))+witness)
    types = root/"types.task"
    propose(trace, types)
    assert "accepted task with 0 declaration" in check(types, trace)
    print("PASS: 8,193 C records, 129 subset types, zero pins")

    if args.library:
        # A stock prune of a named theorem in the middle of hol_lib.
        with open("build/hol_lib.50", "rb") as f, trace.open("wb") as out:
            subprocess.run(["build/holtrace-20261122/holtrace-prune", "ONE_OR_PRIME"],
                           stdin=f, stdout=out, check=True)
        assert trace.read_bytes() == Path("build/prime.50").read_bytes()

        # The requested label can refer backwards past later definitions.
        # Its proof should stop at the right claim and have no temporary labels.
        pruned = root/"pruned.50"
        src = conj.read_bytes().replace(b"/!HTL_1\n", b"")
        trace.write_bytes(src+b"/7 EARLIER_TRUTH\n")
        subprocess.run(["python3", "scripts/task-prune.py", trace, "EARLIER_TRUTH", "-o", pruned],
                       check=True)
        assert b"HT_TASK_KEEP_" not in pruned.read_bytes()
        assert b"C!/\\" not in pruned.read_bytes()
        assert "accepted task" in check(target, pruned)
        print("PASS: named pruning, earlier label and removal of temporary labels")

        _, prime, fermat, *_ = fixture("typed")
        for name, goal, n in [("prime", prime, 61), ("multi", fixture("multi")[0], 119),
                              ("fermat-sparse", fermat, 26)]:
            file = Path("build", name+".50")
            task = root/(name+".task")
            propose(file, task)
            data = task.read_bytes()
            assert data.startswith(b"HTTASK01"+struct.pack("<Q", n)+encode(goal)[16:])
            if name == "fermat-sparse":
                assert data == encode(fermat, *fixture("anchors"))
                formula = run("show", "--infix", task).splitlines()[1]
                assert "(3 <= n)" in formula and "((x EXP n) + (y EXP n))" in formula
            assert f"accepted task with {n} declaration" in check(task, file)
            print(f"PASS: {name}, {n} pins, task SHA-256 {sha256(data).hexdigest()}", flush=True)
