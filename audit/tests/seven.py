"""Exercise both three-equation paths with genuine parent claims."""
from pathlib import Path
import subprocess


def check(data, ok):
    p = subprocess.run(["build/seven"], input=data, capture_output=True, timeout=5)
    want = (0, b"accepted |- (\\p:bool. p) p = p\n") if ok else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (data[:240], p)


trace = Path("tests/seven.50").read_bytes()
body = trace.split(b"\n", 1)[1]
check(trace, True)
check(Path("tests/binary.50").read_bytes(), True)
for other in ("order", "alpha"):
    prefix = Path("tests/"+other+".50").read_bytes()
    absolute = str(1 + sum(line[:1] in (b"c", b"d", b"e", b"f")
                           for line in prefix.splitlines())).encode()
    check(prefix+body.replace(b"1",absolute), True)
# B and the first V both already derive the target at complete record boundaries.
valid_prefixes = {trace.index(b"V@!"), trace.index(b"U1")}
for i in range(len(trace)):
    check(trace[:i], i in valid_prefixes)
for before, after in [
    (b"E!@", b"E@!"), (b"E!@", b"E!!"), (b"E!@", b"E@@"),
    (b"t!\nB#", b"t%\nB#"), (b"t!\nB#", b"t!!\nB#"),
    (b"V@!", b"V!@"), (b"V@!", b"V!!"), (b"V@!", b"V@@"),
    (b"V@!\nt!", b"V@!\nt@"), (b"V$!", b"V!$"), (b"V$!", b"V!!"),
    (b"V$!", b"V$@"), (b"V$!\nt!", b"V$!\nt(!")
]:
    assert before in trace
    check(trace.replace(before, after, 1), False)
print("PASS: seven-rule checker, wrong sides, middle, parent IDs, extra hypotheses and truncation")
