"""Whole-file tests for the typed checker and its linked starters."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile


parser = argparse.ArgumentParser()
parser.add_argument("--prime", action="store_true")
parser.add_argument("--binary", default="build/typed")
args = parser.parse_args()
if not __debug__:
    raise RuntimeError("Python assertions must be enabled")


def run(target, path, valid):
    result = subprocess.run([args.binary, target, path], capture_output=True, timeout=20)
    expected = f"accepted {target} statement in trace context\n".encode() if valid else b""
    assert result.returncode == (0 if valid else 100), (path, target, result)
    assert result.stdout == expected and not result.stderr, result


box = Path("tests/box.50")
run("box", box, True)
run("prime", box, False)
run("fermat", box, False)
raw = box.read_bytes()
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "mutated.50"
    for src, dst in [
        # Our profile requires a claim before the next inference.
        (b"R#", b"R#\nR#"), (b"R#", b"X!"), (b"A#@!", b"A#@@"), (b"box]", b"ind]"),
        (b"pack]unpack", b"pack]pack"), (b"unpack]A]", b"unpack]B]"),
        (b"unpack]A]", b"unpack]A]A]"), (b"unpack]A]", b"unpack]A"),
        (b"b1$box", b"b0box"), (b"b1$box", b"b1$ind"), (b"c$pack", b"c#pack"),
        (b"c#unpack", b"c#pack"), (b"D!", b"D@"), (b"D!", b"D!!"), (b"D!", b"D!\nD!"),
        (b"D!", b"D!\nR!"), (b"D!", b"R!\nD!"), (b"D!", b"D!\nC!again"),
        (b"e0!#", b"e0!!"), (b"t!\nD!", b"t!!\nD!"), (b"t!\nD!", b"D!"),
        (b"t!\n/!", b"t!!\n/!"), (b"t!\n/!", b"/!"),
        (b"e0!#", b"e0!#\nD!"), (b"b0bool", b"b0ind")
    ]:
        assert raw.count(src) == 1, src
        path.write_bytes(raw.replace(src, dst))
        run("box", path, False)
    for extra in [b"\x00", b"D!\n", b"t!\n", b"R!\n", raw]:
        path.write_bytes(raw+extra)
        run("box", path, False)
    path.write_bytes(raw.replace(b"D!\n", b"D0\n"))
    run("box", path, True)
print("PASS: typed box replay, wrong target, changed witness, shadowing, pending requests and claims")

if args.prime:
    prime = Path("build/prime.50")
    data = prime.read_bytes()
    assert sha256(data).hexdigest() == "dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631"
    run("prime", prime, True)
    run("fermat", prime, False)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "mutated.50"
        for src, dst in [(b"]prod]", b"]num]"), (b"]mk_num]", b"]ABS_prod]"),
                         (b"\nS!14)\n", b"\nS!14!\n"), (b"\nT-L&0\n", b"\nT-L&!\n"),
                         (b"\nC!T\n", b"\nC!T\nC!T\n"), (b"\nR&\n", b"\nR" + b"V"*64 + b"\n"),
                         (b"X!\nt!\n", b"X@\nt!\n"), (b"P!@\nt@\n/!ONE_OR_PRIME", b"R!\nt@\n/!ONE_OR_PRIME")]:
            assert src in data
            path.write_bytes(data.replace(src, dst, 1))
            run("prime", path, False)
    print("PASS: prime.50 and wrong goal, type or symbol collision, changed S/T/X, overflow and final inference")

for fixture, count in (("truth", 25), ("conj", 24), ("box", 26)):
    p = subprocess.run([args.binary, "anchors", f"tests/{fixture}.50"],
                       env={**os.environ, "HT_STATS": "1"}, capture_output=True, timeout=20)
    assert p.returncode == 100 and not p.stdout and p.stderr.startswith(f"required={count}\n".encode()), p
print("PASS: declaration cursor advances on the expected equations only")
