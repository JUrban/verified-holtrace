"""A parameter lookup over the same suffix and type keys as the driver."""
import ctypes as ct
import random

word = ct.c_uint64
find = ct.CDLL("build/tvfind.so").ht_tvfind
find.argtypes = [ct.POINTER(word), ct.POINTER(word), word, ct.c_char_p, word]
find.restype = word
rng = random.Random(7831)
suffixes = {b"": 0}
names = []
types = [0, 0, 1, 0]
type_ids = {}


def symbol(text):
    i = 0
    for j in reversed(range(len(text))):
        suffix = text[j:]
        if suffix not in suffixes:
            suffixes[suffix] = len(names)//2 + 1
            names.extend([i << 8 | text[j], rng.getrandbits(64)])
        i = suffixes[suffix]
    return i


def variable(text):
    if text in type_ids:
        return
    type_ids[text] = len(types)//2 + 1
    types.extend([1 << 62 | symbol(text) << 31, rng.getrandbits(64)])
    types.extend([2 << 62 | type_ids[text] << 31 | 1, rng.getrandbits(64)])


for fixed in (b"A", b"BA", b"ABA", b"B", b"X"*1000, b"\x00\xff", b"\x80", b"A\x00"):
    variable(fixed)
for _ in range(500):
    variable(rng.randbytes(rng.randrange(1, 14)))
nb = (word * len(names))(*names)
tb = (word * len(types))(*types)
n = len(types)//2
assert not find(None, None, 0, None, 0)
for text, i in type_ids.items():
    assert not find(nb, tb, i-1, text, len(text))
    assert find(nb, tb, i, text, len(text)) == i
    for arg in (text, text[1:], text[:-1], text+b"\x00", text+b"Z", b"x"+text):
        assert find(nb, tb, n, arg, len(arg)) == type_ids.get(arg, 0)
assert list(nb) == names and list(tb) == types
print("PASS: A parameter type IDs, prefixes, shared suffixes, binary names and count bounds")

resolve = ct.CDLL("build/tvargs.so").test_tvargs
resolve.argtypes = [ct.POINTER(word), ct.POINTER(word), word, ct.c_void_p]
resolve.restype = word
ctx = (word * 6)(ct.addressof(nb), 0, 0, 0, ct.addressof(tb), n)


def vector(args):
    strings = [ct.create_string_buffer(v) for v in args]
    rows = (word * (2*len(args)))()
    for j, v in enumerate(strings):
        rows[2*j], rows[2*j+1] = ct.addressof(v), len(args[j])
    out = (word * (len(args)+2))(*([2**64-1]*(len(args)+2)))
    before = bytes(ctx), bytes(rows)
    ok = resolve(ctx, rows, len(args), ct.byref(out, 8))
    assert before == (bytes(ctx), bytes(rows))
    assert out[0] == out[-1] == 2**64-1
    assert ok == all(v in type_ids for v in args)
    if ok:
        assert out[1:-1] == [type_ids[v] for v in args]


vector([])
vector([b"A", b"B"])
vector([b"A", b"B", b"missing"])
vector([b"missing", b"B"])
vector([b"A", b"missing", b"B"])
vector(list(type_ids))
vector([b"A", b"BA", b"ABA", b"B", b"A"]*100)
assert list(nb) == names and list(tb) == types
print("PASS: A parameter vector, unknown names, order, empty and long lists, output canaries")
