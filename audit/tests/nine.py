"""Integration tests for the S queue, intervening declarations and publication."""
from pathlib import Path
import subprocess


def fixture(name):
    return Path("tests", name + ".50").read_bytes()


def check(data, ok):
    p = subprocess.run(["build/nine"], input=data, capture_output=True, timeout=10)
    want = (0, b"accepted |- (\\p:bool. p) p = p\n") if ok else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (data[:320], p)


def append_beta(prefix, binder):
    return prefix + fixture("eight").split(b"\n", 1)[1].replace(b"1", binder)


for name in ("seven", "eight", "abs", "nine", "binary"):
    check(fixture(name), True)
data = fixture("nine")
prefix = data.split(b"S!$!", 1)[0]
for bad in (b"S", b"S!", b"S!$", b"S!$!#", b"S@$!", b"S!0!", b"S!$0", b"S!$#", b"S!$!$0",
            b"T!$!", b"S!$!\nS!$!", b"S!$!\nR!"):
    check(data.replace(b"S!$!", bad), False)
check(data.replace(b"S!$!", b"S!$!$$"), True)  # first match
check(data.replace(b"S!$!", b"S!$!$$" + b"$$" * 300), True)
check(prefix + b"S!$!\n", False)
check(data + b"S!\nt!\n", True)
check(data + b"S!\n", False)
check(data + b"S!\nt!!\n", False)
check(data + b"S!\nt@\n", False)
check(data + b"S!\nt!\nT!\nt!\n", False)
# The result of substituting x for y under a binder named x must
# leave x free. A different fresh binder still gives the same claim.
capture = append_beta(fixture("scapture"), b"B")
check(capture, True)
check(append_beta(fixture("scapture-rel"), b"B"), True)
check(capture.replace(b"d0x'", b"d0z"), True)
check(capture.replace(b"f1 3 1", b"f1 1 1"), False)
# One distinct hypothesis remains when two have the same image.
collapse = append_beta(fixture("collapse"), b"7")
check(collapse, True)
check(collapse.replace(b"t%!", b"t%%!"), False)
check(collapse.replace(b"t%!", b"t!"), False)
check(collapse.replace(b"t%!", b"t%$!"), False)
print("PASS: nine-rule driver, INST, capture avoidance, collapse, malformed queues and publication")
