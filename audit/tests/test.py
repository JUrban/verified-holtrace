"""Black-box checks against an independent description of this slice."""
from pathlib import Path
import random
import re
import resource
import subprocess

from pure import generate

binary = "build/slice"
reference = "build/holtrace-20261122/holtrace-verify"
proof = Path("tests/derive.50").read_bytes()
short = Path("tests/refl.50").read_bytes()
head = proof[:proof.index(b'U&')]
body = re.compile(rb'(R&\nt%\n|U&\nt&&\nZ!!\nt%\n)(V!!\nt%\n)*B#\nt!\nV!@\nt!\n')
success = b"verified |- (\\p:bool. p) p = p\n"
rng = random.Random(1837)


def check(data):
    valid = data.startswith(head) and body.fullmatch(data[len(head):]) is not None
    r = subprocess.run([binary], input=data, capture_output=True, timeout=2)
    assert (r.returncode, r.stdout) == ((0, success) if valid else (100, b'')), data
    assert not r.stderr


for data in (short, proof, proof.replace(b'V!!\nt%\n', b'V!!\nt%\n' * 10000)):
    check(data)
    run = subprocess.run([reference], input=data, capture_output=True, check=True)
    total = data.count(b'\nt')
    assert f'3 types, 8 terms, {total} infs, {total} thms, 0 typedefs'.encode() in run.stderr

# The general fixture exercises all ten pure rules. The specialized slice
# must reject this wider grammar even though it derives the same end goal.
mixed = Path("tests/pure.50").read_bytes()
assert mixed == generate()
assert set(b"RUBVEFPZST") <= {line[0] for line in mixed.splitlines()[1:]}
check(mixed)
run = subprocess.run([reference], input=mixed, capture_output=True, check=True)
assert b"8 types, 19 terms, 11 infs, 11 thms, 0 typedefs" in run.stderr

eight = Path("tests/eight.50").read_bytes()
assert eight == generate(True)
assert set(b"RUBVEFPZ") == {l[0] for l in eight.splitlines()[1:] if l[0] < ord("a")}
check(eight)
run = subprocess.run([reference], input=eight, capture_output=True, check=True)
assert b"5 types, 12 terms, 9 infs, 9 thms, 0 typedefs" in run.stderr

# C requires ordered, unique hypotheses and an exact conclusion.
for name in ("order", "collapse", "alpha"):
    data = Path(f"tests/{name}.50").read_bytes()
    check(data)
    run = subprocess.run([reference], input=data, capture_output=True)
    if name == "alpha":
        assert run.returncode == 100 and b"conclusion mismatch" in run.stderr
    else:
        assert run.returncode == 0 and b"verified" in run.stderr

# The first named theorem of the pruned Fermat prefix introduces T.
truth = Path("tests/truth.50").read_bytes()
check(truth)
run = subprocess.run([reference], input=truth, capture_output=True, check=True)
assert b"7 types, 22 terms, 8 infs, 8 thms, 0 typedefs" in run.stderr
alias = truth.replace(b"t9\n", b"t7\n")
run = subprocess.run([reference], input=alias, capture_output=True, timeout=2)
assert run.returncode == 100 and b"conclusion mismatch" in run.stderr
check(alias)
omitted = Path("tests/omitted.50").read_bytes()
assert omitted == truth[:truth.index(b'c%T\n')+4] + b"R!\ne$)!\ne%!@\nt!\n"
check(omitted)
run = subprocess.run([reference], input=omitted, capture_output=True, check=True)
assert b"5 types, 12 terms, 2 infs, 1 thms, 0 typedefs" in run.stderr
conj = Path("tests/conj.50").read_bytes()
assert conj.startswith(truth)
check(conj)
run = subprocess.run([reference], input=conj, capture_output=True, check=True)
assert b"9 types, 51 terms, 18 infs, 18 thms, 0 typedefs" in run.stderr

# C accepts these too. Neither trace proves our precise target under our policy.
for other in (proof.replace(b'd#p', b'd#q'), proof.replace(b'B#', b'X!')):
    subprocess.run([reference], input=other, capture_output=True, check=True)
    check(other)

# Constrain the Python driver and every subprocess. Never run C on fuzz input.
resource.setrlimit(resource.RLIMIT_AS, (128 << 20, 128 << 20))
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
for i in range(len(proof)):
    check(proof[:i])
    check(proof[:i] + b'\x00' + proof[i+1:])
    check(proof[:i] + proof[i+1:])
for bad in (b'aA', b'b0x', b'b2!!fun', b'c!bad', b'd!x', b'e!!!', b'f!!!',
            b'V!!', b'V!1VVVVVVVVVVVV', b't!', b'S!#!', b'T!@!', b'X!',
            b'A!]x]', b'C!c\nC!c', b'D!', b'/!ok', b',!!', b';', b'\r', b'\xff'):
    check(proof + bad + b'\n')
    check(head + bad + b'\n' + short[len(head):])
for _ in range(1200):
    data = rng.choice((short, proof, rng.randbytes(rng.randrange(1024))))
    pos = rng.randrange(len(data) + 1)
    check(data[:pos] + rng.randbytes(rng.randrange(7)) + data[pos + rng.randrange(6):])

# Controlled allocation failure, including a complete valid prefix.
def limited():
    resource.setrlimit(resource.RLIMIT_AS, (8 << 20, 8 << 20))


oversize = proof.replace(b'V!!\nt%\n', b'V!!\nt%\n' * 1000000)
run = subprocess.run([binary], input=oversize, capture_output=True,
                     preexec_fn=limited, timeout=3)
assert run.returncode == 111 and not run.stdout
print('PASS: differential controls, truncation, mutations, seeded fuzz, allocation failure')
