"""The caller reports acceptance only after the fixed beta goal is reached."""
from pathlib import Path
import subprocess


def check(data, ok):
    p = subprocess.run(["build/inference"], input=data, capture_output=True, timeout=5)
    want = (0, b"accepted |- (\\p:bool. p) p = p\n") if ok else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (data[:200], p)


def fixture(name):
    return Path("tests", name+".50").read_bytes()


def mutate(trace, before, after):
    assert before in trace
    check(trace.replace(before, after, 1), False)


binary = fixture("binary")
body = binary.split(b"\n", 1)[1]
order = fixture("order")
check(binary, True)
check(fixture("alpha")+body, True)
check(order+body, True)
check(order.replace(b"t$!#", b"t!$#")+body, True)
check(order, False)
check(binary+body*100, True)
for n in range(len(binary)):
    check(binary[:n], False)
for replacement in [b"t$#", b"t!#", b"t$!$#", b"t$!$", b"t$!!", b"t$!##"]:
    mutate(order+body, b"t$!#", replacement)
for before, after in [
    (b"Z!!\nt%", b"Z!!\nt&%"), (b"Z!!\nt%", b"Z!!\nt!"),
    (b"Z!!\nt%", b"Z!!\nt&"), (b"Z!!", b"Z!@"),
    (b"P!@", b"P@!"), (b"P!@", b"P!!"), (b"P!@", b"P!#"),
    (b"P!@\nt&&", b"P!@\nt&"), (b"P!@\nt&&", b"P!@\nt&&&"),
    (b"P!@\nt&&", b"P!@\nt&%"), (b"R&", b"R%"), (b"d#p", b"d#q")
]:
    mutate(binary, before, after)
print("PASS: EQ_MP and DEDUCT_ANTISYM, order, deletion, duplicate, wrong parent, truncated input")
