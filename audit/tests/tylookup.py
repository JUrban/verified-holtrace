"""Exact type name and arity checks over the actual read-only x86 search."""
import ctypes as ct
import random

word = ct.c_uint64
lookup = ct.CDLL("build/tylookup.so").ht_tylookup
lookup.argtypes = [ct.c_char_p, word, ct.c_void_p, word, word]
lookup.restype = word
rng = random.Random(782315)
operators = [(b"ind", 0), (b"num", 0), (b"prod", 2), (b"proD", 1),
             (b"num\0", 0), (b"x" * 8000, 7), (b"x" * 7999 + b"y", 7)]
for i in range(220):
    operators.append((b"t" + bytes([i]) + rng.randbytes(i % 41), rng.randrange(20)))
rows = (word * (4 * len(operators)))()
refs = []
expected = {}
for i, (name, arity) in enumerate(operators):
    ref = ct.create_string_buffer(name)
    refs.append(ref)
    stamp = rng.randrange(1, 2**31)
    expected[name, arity] = stamp
    rows[4*i:4*i+4] = ct.addressof(ref), len(name), arity, stamp
before = bytes(rows)
for name, arity in operators:
    for m in {0, arity, arity + 1, 2**64 - 1}:
        for alt in (name, name + b"x", name[1:], name[:-1], name[::-1], b"fun", b"bool"):
            got = lookup(alt, len(alt), rows, len(operators), m)
            assert got == expected.get((alt, m), 0)
assert not lookup(b"prod", 4, None, 0, 2)
assert not lookup(b"prod", 4, rows, 2, 2)
assert lookup(b"prod", 4, rows, 3, 2) == expected[b"prod", 2]
assert bytes(rows) == before
print("PASS: operator lookup, similar and long names, embedded zeros, row visibility and arity")

fresh = ct.CDLL("build/opfresh.so").ht_opfresh
fresh.argtypes = [ct.c_char_p, word, ct.c_void_p, word]
fresh.restype = word
for n in (0, 1, 2, 20, len(operators)):
    live = {k for k, _ in operators[:n]}
    for name, _ in operators:
        for alt in (name, name + b"x", name[1:], name[:-1], name[::-1], b"fun", b"bool"):
            assert fresh(alt, len(alt), rows, n) == (alt not in live)
assert bytes(rows) == before
print("PASS: operator freshness across all arities and row prefixes")
