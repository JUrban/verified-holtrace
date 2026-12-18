"""A separate typed goal is compared against the exact named conclusion."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, "scripts")
sys.path.insert(0, "benchmark")
from goal import encode
from eight import index


def check(trace, expected, ok):
    goal.write_bytes(expected)
    p = subprocess.run(["build/specified", goal], input=trace, capture_output=True, timeout=10)
    want = (0, b"accepted supplied goal\n") if ok else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (trace[-130:], expected[:32], p)


def equation(ty, x, y):
    return ["Comb", ["Comb", ["Equal", ty], x], y]


def deep(n):
    # f takes n Boolean arguments. At the leftmost f the comparator has
    # n right arguments, one equation side and the variable type pending.
    src = [b"HOLTrace 1", b"b0bool"]
    for i in range(n):
        src.append(b"b2 0 " + index(i) + b"fun")
    src += [b"c2=", b"d0p", b"d" + index(n) + b"f"]
    for i in range(n):
        src.append(b"e" + index(n-i-1) + b" " + index(i+2) + b" 1")
    last = index(n+2)
    src += [b"R" + last, b"e1 0 " + last, b"e0 " + index(n+3) + b" " + last, b"t" + index(n+4)]
    side = [514]*n + [512, 256+ord("f")] + [518, 516]*n + [516] + [512, 256+ord("p"), 516]*n
    words = [514, 514, 513, 516] + side + side
    return b"\n".join(src) + b"\n", struct.pack(f"<{len(words)}H", *words)


with tempfile.TemporaryDirectory() as tmp:
    goal = Path(tmp, "expected")
    pure = Path("tests/pure.50").read_bytes()
    capture = Path("tests/tcapture.50").read_bytes()
    beta = encode(json.loads(Path("tests/beta.json").read_text()))
    tc = encode(json.loads(Path("tests/tcapture.json").read_text()))
    check(pure, tc, False)
    check(capture, beta, False)
    check(pure[:-1], beta, False)
    check(capture + b"/!HT_PURE_BETA\n", tc, True)
    for trace, tokens in [(pure, beta), (capture, tc)]:
        check(trace, tokens, True)
        check(trace, tokens + b"\x00\x00", False)
        for i in range(len(tokens)):
            check(trace, tokens[:i], False)
            check(trace, tokens[:i] + bytes([tokens[i] ^ 1]) + tokens[i+1:], False)

    x = ["Var", "x", "bool"]
    y = ["Var", "y", "bool"]
    lhs = ["Abs", "x", "bool", x]
    rhs = ["Abs", "y", "bool", y]
    fn = ["Fun", "bool", "bool"]
    alpha = Path("tests/alpha.50").read_bytes().replace(b"e$!#", b"e$!@")
    # R accepts the alpha-equivalent claim, but the specified goal is exact.
    for a in (lhs, rhs):
        for b in (lhs, rhs):
            check(alpha, encode(equation(fn, a, b)), a == rhs and b == lhs)

    for src, ty in [(b"b0ind", "ind"), (b"aA_long", ["Tyvar", "A_long"])]:
        trace = b"HOLTrace 1\nb0bool\n" + src + b"\nb2 1 0fun\nb2 1 2fun\nc3=\nd1long_name\nR1\ne2 0 1\ne0 2 1\nt3\n"
        v = ["Var", "long_name", ty]
        check(trace, encode(equation(ty, v, v)), True)
        check(trace, encode(equation(ty, v, ["Var", "long_nam", ty])), False)
    choice = b"HOLTrace 1\nb0ind\nb0bool\nb2 0 1fun\nb2 2 0fun\nb2 3 1fun\nb2 3 4fun\nc5=\nc3@\nR1\ne4 0 1\ne1 2 1\nt3\n"
    sel = ["Select", "ind"]
    check(choice, encode(equation(["Fun", ["Fun", "ind", "bool"], "ind"], sel, sel)), True)
    check(*deep(6142), True)
    check(*deep(6143), False)
print("supplied goals, alpha variants, types, choice, truncation, mutations and stack bounds")
