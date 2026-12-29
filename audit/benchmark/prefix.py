"""Produce a medium-sized complete test with the 26th pin as final claim."""
from pathlib import Path
import hashlib
import re
import sys


def absolute(n):
    digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUV"
    return (absolute(n//32) if n >= 32 else b"") + bytes([digits[n%32]])


with Path("build/fermat-pruned.50").open("rb") as f:
    data = f.read(int(sys.argv[1]) << 20)
line = data.rindex(b"\nt", 0, data.rindex(b"\n")) + 1
end = data.index(b"\n", line) + 1
pins = data[:812942]
if hashlib.sha256(pins).hexdigest() != "1b87ef0ac24271d097cf5b7be5829a09741b27e0c045bf08c1689faaace2fb8a":
    raise ValueError("unexpected pinned prefix")
theorem = pins.count(b"\nt")-1
term = len(re.findall(rb"\n[cdef]", pins))-1
if end <= len(pins) or not pins.endswith(b"\nt!\n"):
    raise ValueError("missing declaration claim")
# Repeat the <= defining theorem by empty term substitution.
suffix = b"S"+absolute(theorem)+b"\nt"+absolute(term)+b"\n"
out = Path(sys.argv[2])
out.write_bytes(data[:end]+suffix)
with out.open("rb") as f:
    print(out, end+len(suffix), suffix, hashlib.file_digest(f, "sha256").hexdigest())
