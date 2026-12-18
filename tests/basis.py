"""MONO_EXISTS with five fixed equations and arbitrary auxiliary constants."""
from hashlib import sha256
from pathlib import Path
import subprocess

data = Path("build/mono-exists.50").read_bytes()
assert sha256(data).hexdigest() == "2b962f90cda08c8ad3d54ffd585199c260b8a7c1d1d4334884c1f0ae777605c2"
last = b"P!@\nt@\n/!MONO_EXISTS\n"
assert data.endswith(last)
prefix = data[:-len(last)]


def check(payload, ok=False, program="build/basis"):
    result = subprocess.run([program], input=payload, capture_output=True, timeout=10)
    want = (0, b"accepted MONO_EXISTS\n") if ok else (100, b"")
    assert (result.returncode, result.stdout) == want and not result.stderr, (payload[-140:], result)


def auxiliary(name, body=b"9", claimed=None):
    # Slot 9 is T, slot 4 is the free Boolean p. Term slot 3RF is
    # MONO_EXISTS. Its final P uses the same two earlier theorem slots.
    if claimed is None:
        claimed = body
    return (b"d0 " + name + b"\ne1 0!\ne0!" + body + b"\nC!" + name +
            b"\nc0 " + name + b"\ne1 0!\ne0!" + claimed + b"\nt!\n")


def insert(extra):
    return prefix + extra + b"P@#\nt3RF\n/!MONO_EXISTS\n"


check(data, True)
check(data.replace(b"d%p\n", b"d%z\n", 1))
check(data.replace(b"C!F\n", b"C!F\nC!T\n"))
check(data.replace(b"C!?!\n", b"C!~\n"))
check(data.replace(b"C!?!\n", b"C!other\n"))
check(data.replace(b"C!?!\n", b"C-1 ?!\n"), True)
check(data.replace(b"C!?!\n", b"C-2 ?!\n"))
check(prefix)
check(prefix + b"X!\n" + last)
for name in [b"ALT", b"ALT2", b"U", b"TT", b"=X", b"@X"]:
    check(insert(auxiliary(name)), True)
# One-byte suffixes T and U actually hash to the same bucket.
assert (84 * 0x61c88647) >> 32 == (85 * 0x61c88647) >> 32
# The launcher makes the proposed row from the actual C line, so the
# extra name matches its own descriptor even in these shadowing attacks.
for name in [b"T", b"/\\", b"==>", b"!", b"?", b"F", b"~", b"?!", b"=", b"@", b""]:
    check(insert(auxiliary(name)))
check(insert(auxiliary(b"T\xff")))  # Outside the printable record alphabet.
extra = auxiliary(b"ALT")
check(insert(extra), program="build/mono")
check(insert(auxiliary(b"ALT", b"4")))
check(insert(auxiliary(b"ALT", b"9", b"4")))
check(insert(auxiliary(b"ALT", b"9", b"7")))
check(insert(extra.replace(b"d0 ALT", b"d0 OTHER")))
check(insert(extra.replace(b"c0 ALT", b"c0 T")))
check(insert(extra.replace(b"c0 ALT", b"d0 ALT")))
check(insert(extra.replace(b"C!ALT", b"C@ALT")))
check(insert(extra.replace(b"t!\n", b"t@\n")))
check(insert(extra.replace(b"t!\n", b"t!!\n")))
check(prefix + extra.split(b"t!\n")[0] + b"P!@\nt3RF\n/!MONO_EXISTS\n", True)
check(data + b"C!extra\n"*8192)
print("PASS: five MONO_EXISTS pins, auxiliary definitions, collisions, shadowing, closure and claim pairing")
