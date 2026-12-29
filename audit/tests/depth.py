"""Exact path lengths, including the last free-variable leaf."""
import json
from pathlib import Path
import subprocess
import tempfile


def number(n):
    digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUV"
    buf = bytearray()
    while n:
        buf.append(digits[n % 32])
        n //= 32
    return bytes(buf[::-1] or b"0")


prime = Path("build/prime.50").read_bytes()
assert prime.endswith(b"t@\n/!ONE_OR_PRIME\n")
slots = sum(prime.count(b"\n"+bytes([c])) for c in b"cdef")
assert slots == 176338


def nested(n):
    # Prove reflexivity of \x. g (... (g x)), then reissue the original
    # closed statement using an empty substitution. The lambda has a free
    # occurrence of x in its body at precisely the advertised depth.
    return (prime + b"d1deep_g\nd0deep_x\n" +
            (b"e0 "+number(slots)+b"!\n")*(n-1) +
            b"f1 "+number(slots+1)+b"!\nR!\nb2 1 0fun\nb2 1!fun\n" +
            b"c!=\ne@!@\ne0!#\nt!\nS@\nt"+number(slots-2)+b"\n")


with tempfile.TemporaryDirectory(dir="build") as directory:
    path = Path(directory)/"deep.50"
    for depth in (1024, 1025, 2113, 8192, 8193):
        path.write_bytes(nested(depth))
        report = json.loads(subprocess.check_output(["build/depth", path]))
        assert report["body_depth"] == depth
        with path.open("rb") as f:
            subprocess.run(["build/holtrace-20261122/holtrace-verify"], stdin=f, check=True)
        for binary, limit in [("verified-holtrace",1024), ("checker-deep",8192)]:
            p = subprocess.run(["build/"+binary,"prime",path], capture_output=True)
            assert p.returncode == (0 if depth<=limit else 100), (binary,depth,p)
            assert not p.stderr
            assert p.stdout == (b"accepted prime statement in trace context\n"
                                if depth <= limit else b"")
print("PASS: exact projection frame boundaries, including the last leaf")
