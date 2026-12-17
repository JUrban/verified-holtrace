"""Cross-check every suffix ID against exact Python bytes, including NULs."""
import ctypes as C
import mmap
import random

Word = C.c_uint64


class Result(C.Structure):
    _fields_ = [("id", Word), ("count", Word)]


intern = C.CDLL("build/name.so").ht_name
intern.restype = Result
intern.argtypes = [C.c_void_p, Word, C.c_void_p, Word, Word, C.c_void_p]
page = mmap.PAGESIZE
region = mmap.mmap(-1, page * 3)
guard = C.addressof(C.c_char.from_buffer(region))
protect = C.CDLL(None).mprotect
protect.argtypes = [C.c_void_p, C.c_size_t, C.c_int]
assert not protect(guard, page, 0)
assert not protect(guard + 2 * page, page, 0)

capacity = 300000
heads = (Word * (1 << 24))()
records = (Word * (2 * capacity))()
known = {b"": 0}
rand = random.Random(127)


def check(name, start=False):
    n = len(name)
    assert 0 < n <= page
    src = guard + page if start else guard + 2 * page - n
    C.memmove(src, name, n)
    result = intern(src, n, records, len(known) - 1, capacity, heads)
    tail = 0
    for i in reversed(range(n)):
        index = known.setdefault(name[i:], len(known))
        assert records[2 * (index - 1)] == (tail << 8) | name[i]
        tail = index
    assert (result.id, result.count) == (tail, len(known) - 1)


assert not intern(guard, 0, guard, 0, 0, guard).id
assert not intern(b"x", 1, guard, 0, 0, heads).id
for b in range(256):
    check(bytes([b]))
for name in [b"bool", b"foobar", b"bar", b"foobaz", b"a b", b"B\0a", b"A" * page]:
    check(name)
    check(name, True)
for i in range(10000):
    check(rand.randbytes(rand.randrange(1, 41)), i % 2 == 0)
n = len(known) - 1
assert n < capacity
assert intern(b"bar", 3, records, n, n, heads).id == known[b"bar"]
assert not intern(b"new name", 8, records, n, n, heads).id
assert intern(b"foobar", 6, records, n, n, heads).count == n
# Only the two-byte suffix of a fresh name fits. Failure must stop.
assert b"yz" not in known and b"xyz" not in known
assert not intern(b"xyz", 3, records, n, n + 1, heads).id
assert records[2*n] == known[b"z"] * 256 + ord("y")
print(f"PASS: {n} distinct suffixes, reuse, guarded input, full and partial failure")
