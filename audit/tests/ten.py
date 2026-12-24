"""Integration tests for type binding, projection, set equality and publication."""
from pathlib import Path
import subprocess


def fixture(name):
    return Path("tests", name + ".50").read_bytes()


def check(data, ok):
    p = subprocess.run(["build/ten"], input=data, capture_output=True, timeout=10)
    want = (0, b"accepted |- (\\p:bool. p) p = p\n") if ok else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (data[:320], p)


for name in ("seven", "eight", "abs", "nine", "binary", "ten"):
    check(fixture(name), True)
# Relocate the T benchmark body across two independent term blocks.
rel = fixture("tcapture-rel")
twice = rel + rel[rel.index(b"c4="):] + fixture("eight").split(b"\n", 1)[1].replace(b"1", b"N")
check(twice, True)
check(twice.replace(b"f5$^", b"f5^^"), False)
# Only the final theorem-name record is outside the ten-rule grammar.
pure, export, end = fixture("pure").rsplit(b"\n", 2)
assert export == b"/!HT_PURE_BETA" and end == b""
check(pure + b"\n", True)
check(fixture("pure"), False)
data = fixture("ten")
step = b"T0 1 0"
assert data.startswith(fixture("tcapture"))
# The free x:A becomes x:bool under a binder previously called x:bool.
check(data.replace(b"d0x'", b"d0z"), True)
check(data.replace(b"f5 4 2", b"f5 2 2"), False)  # captured
check(data.replace(b"f5 4 2", b"f5 4 4"), False)  # captured
check(data.replace(b"f5 4 2", b"f5 2 4"), False)  # changed free name
check(data.replace(step, step + b" 1 2"), True)
check(data.replace(step, step + b" 1 1" * 300), True)
for bad in (b"T", b"T0", b"T0 1", b"T0 1 0 1", b"T1 1 0", b"T0 0 1", b"T0 1 8",
            b"T0 1 0 5 5", b"T0 1 1 1 0", b"T0 1 0\nT0", b"T0 1 0\nS0"):
    check(data.replace(step, bad), False)
check(data + b"T!\nt!\n", True)
check(data + b"T!\nt!\nS!\nt!\n", True)
check(data + b"T!\n", False)
check(data + b"T!\nt!!\n", False)
check(data + b"T!\nt@\n", False)
# Type instantiation collapses two distinct source hypotheses to one.
collapse = fixture("tcollapse") + fixture("eight").split(b"\n", 1)[1].replace(b"1", b"D")
check(collapse, True)
for bad in (b"tB", b"t7 B", b"t3 3 B", b"t3 7 B", b"t3 A"):
    check(collapse.replace(b"t3 B", bad), False)
print("PASS: ten-rule checker, INST_TYPE, capture avoidance, collapse and invalid type operands")
