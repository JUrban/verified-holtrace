"""Run alpha-sensitive REFL claims inside the general assembly driver."""
from pathlib import Path
import subprocess


def check(data, ok, binary="cached"):
    p = subprocess.run(["build/"+binary], input=data, capture_output=True, timeout=5)
    want = (0, b"accepted |- (\\p:bool. p) p = p\n") if ok else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (binary, data[:140], p)


alpha = Path("tests/alpha.50").read_bytes()
unary = Path("tests/unary.50").read_bytes()
body = unary.split(b"\n", 1)[1]
trace = alpha + body
check(trace, True)
check(trace, False, "unary")
check(alpha, False)  # Correct REFL, wrong final theorem.
check(unary, True)
check(alpha + alpha.split(b"\n", 1)[1]*200 + body, True)
check(alpha.replace(b"e$!#", b"e$!@") + body, True)
# Each claimed lambda must close its own variable. A free occurrence of
# the other variable invalidates the claim even with the same type.
for before, after in [(b"f#!!", b"f#!@"), (b"f###", b"f##!"), (b"f###", b"f#!#"),
                      (b"R!", b"R#"), (b"t!", b"t!!"), (b"t!", b"t@")]:
    check(alpha.replace(before, after) + body, False)
for i in range(len(trace)):
    check(trace[:i], False)
check(trace.replace(b"d#p", b"d#q"), False)
print("PASS: cached REFL, binder renaming, free variables, cache growth, truncations and exact EOF")
