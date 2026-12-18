"""A descriptors after the three operands, bounded on both sides by guard pages."""
import ctypes as ct
import mmap
import random
import sys
from pathlib import Path

word = ct.c_uint64
desc = ct.CDLL("build/descriptor.so").ht_descriptor
desc.argtypes = [ct.c_void_p, word, ct.c_void_p, word]
desc.restype = word
protect = ct.CDLL(None).mprotect
protect.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_int]
page = mmap.PAGESIZE


def guarded():
    data = mmap.mmap(-1, 3 * page, prot=mmap.PROT_READ | mmap.PROT_WRITE)
    base = ct.addressof(ct.c_ubyte.from_buffer(data))
    for offset in (0, 2*page):
        assert protect(base + offset, page, 0) == 0
    return data, base + page


src, a = guarded()
dst, p = guarded()


def test(payload, cap, left=False):
    n = len(payload)
    assert n <= page and 16*cap <= page
    start = a if left else a + page - n
    rows = p if left else p + page - 16*cap
    ct.memmove(start, payload, n)
    ct.memset(p, 0xa5, page)
    result = desc(start, n, rows, cap)
    parts = payload.split(b"]")
    names = parts[1:-1]
    good = 3 <= len(names) <= cap and all(names) and not (parts[0] or parts[-1])
    assert result == (len(names) if good else 0), (payload, cap, result)
    assert ct.string_at(start, n) == payload
    if left:
        assert ct.string_at(p + 16*cap, page - 16*cap) == b"\xa5" * (page - 16*cap)
    else:
        assert ct.string_at(p, rows - p) == b"\xa5" * (rows - p)
    if good:
        pos = start + 1
        for i, name in enumerate(names):
            q, size = (word * 2).from_address(rows + 16*i)
            assert q == pos and size == len(name)
            pos += 1 + size
        assert pos == start + n
    return good


def stream(path):
    count = 0
    with Path(path).open("rb") as lines:
        for line in lines:
            if not line.startswith(b"A"):
                continue
            suffix = line[line.index(b"]"):-1]
            cap = suffix.count(b"]") - 1
            assert test(suffix, cap)
            assert not test(suffix, cap - 1)
            count += 1
    assert count
    print(f"PASS: {count} type descriptors in {path}")


for path in sys.argv[1:] or ["tests/box.50"]:
    stream(path)
for payload in [b"]one]abs]rep]", b"]prod]ABS_prod]REP_prod]A]B]", b"]x]y]z]\x00]\xff]"]:
    for n in range(len(payload)+1):
        for cap in range(7):
            test(payload[:n], cap, n % 2)
for b in range(256):
    test(b"]a]b]" + bytes([b]) + b"]", 3, b % 2)
test(b"]" + b"x" * (page - 6) + b"]b]c]", 3)
test(b"]" + b"ab]" * 256, 256)
rng = random.Random(273)
for i in range(4096):
    data = bytes(rng.choice([93, 93, 65, 66, 0, 128, 255]) for _ in range(rng.randrange(64)))
    test(data, rng.randrange(32), i % 2)
print("PASS: descriptor slices, both guard edges, all bytes, capacity, truncations and seeded inputs")
