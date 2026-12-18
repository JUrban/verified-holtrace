"""The complete substitution-free driver, with dedicated ABS tests."""
from pathlib import Path
import subprocess


def check(data, ok):
    p = subprocess.run(["build/eight"], input=data, capture_output=True, timeout=5)
    want = (0, b"accepted |- (\\p:bool. p) p = p\n") if ok else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (data[:230], p)


def fixture(name):
    return Path("tests", name + ".50").read_bytes()


for name in ("seven", "eight", "binary", "abs"):
    check(fixture(name), True)
for name in ("eight", "abs"):
    data = fixture(name)
    good = {data.index(b"V@!"), data.index(b"U1")} if name == "eight" else set()
    for cut in range(len(data)):
        check(data[:cut], cut in good)

data = fixture("abs")
for before, after in [
    (b"F!!", b"F!@"), (b"F!!", b"F$!"), (b"F!!", b"F@!"),
    (b"t^!", b"t!"), (b"t^!", b"t^^!"), (b"t^!", b"t%!"),
    (b"t^!", b"t^%"), (b"t^!", b"t^#"), (b"t^!", b"t^$"),
    (b"f$@%", b"f$%%"), (b"f$@%", b"f$@@"),
    (b"e@@!\ne%!@", b"e@@!\ne%!#")
]:
    assert before in data
    check(data.replace(before, after, 1), False)

# Both sides and the binder agree, but p is free in the parent hypothesis.
check(data.replace(b"F!!", b"F$!").replace(b"f$@%", b"f$%%"), False)
# A repeated slot with the same name and type still denotes the free p.
check(data.replace(b"d#q", b"d#p"), False)
check(data + data.split(b"\n", 1)[1] * 100, True)
print("PASS: eight rules, ABS parent and hypotheses, free-variable check and truncations")
