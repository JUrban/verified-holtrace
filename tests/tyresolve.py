"""The linked resolver reads b payloads into a real, collision-heavy pool."""
import ctypes as ct

word = ct.c_uint64
ptr = ct.POINTER(word)
lib = ct.CDLL("build/tyresolve.so")
resolve = lib.test_tyresolve
resolve.argtypes = [ct.c_char_p, word, ptr, ptr, word]
resolve.restype = word
extend = ct.CDLL("build/tyextend.so").test_tyextend
extend.argtypes, extend.restype = resolve.argtypes, word
bfull = ct.CDLL("build/bfull.so").test_bfull
bfull.argtypes, bfull.restype = resolve.argtypes, word
intern = ct.CDLL("build/tybuild.so").test_tybuild
intern.argtypes = [ptr, word]
intern.restype = word
classes = (ct.c_ubyte * 512).in_dll(ct.CDLL("build/typaram.so"), "ht_class_data")
ctx = (word * 60)()
slots = (word * 5)()
rows = (word * 16)()
records = (word * 128)()
heads = (word * (1 << 24))()
ctx[4:8] = ct.addressof(records), 0, 64, ct.addressof(heads)
ctx[12:15] = ct.addressof(slots), 2, 2
ctx[18] = ct.addressof(classes)
ctx[57:60] = ct.addressof(rows), 4, 2
raw = [ct.create_string_buffer(n) for n in (b"prod", b"ind", b"box", b"three")]
b = intern(ctx, 0)
assert b == 1 and intern(ctx, 1) == 2
a = intern(ctx, 1 << 62 | 1 << 31)
slots[:] = [a, b, 0xfeed, 0xaced, 0x3344]


def fun(x, y):
    result = intern(ctx, 2 << 62 | x << 31 | y)
    assert result
    return result


stamp = [b]
for _ in range(5):
    stamp.append(fun(b, stamp[-1]))
for i, (k, arity) in enumerate([(1, 2), (0, 0), (3, 1), (4, 3)]):
    rows[4*i:4*i+4] = ct.addressof(raw[i]), len(raw[i].value), arity, stamp[k]


def test(payload, want=0, cap=3):
    room = (word * (cap + 4))()
    tmp = ct.cast(ct.byref(room, 8), ptr)
    state = list(ctx)
    old = bytes(rows), bytes(slots)
    got = resolve(payload, len(payload), ctx, tmp, cap)
    assert got == want, (payload, got, want)
    state[5] = ctx[5]
    assert list(ctx) == state and old == (bytes(rows), bytes(slots))
    assert room[0] == room[-1] == 0
    # Fresh slot required, even for an already-interned type.
    assert extend(payload, len(payload), ctx, tmp, cap) == 0
    assert list(ctx) == state and old == (bytes(rows), bytes(slots))
    ctx[14] = 3
    assert extend(payload, len(payload), ctx, tmp, cap) == want
    assert slots[:] == [a, b, want or 0xfeed, 0xaced, 0x3344]
    assert ctx[13] == 2 + bool(want)
    assert room[0] == room[-1] == 0
    slots[2], ctx[13], ctx[14] = 0xfeed, 2, 2
    assert list(ctx) == state and old == (bytes(rows), bytes(slots))


def app(k, *xs):
    result = b
    for x in reversed(xs):
        result = fun(x, result)
    return fun(2, fun(stamp[k], result))


test(b"0ind", app(0), cap=0)
test(b"1@box", app(3, a))
test(b"2@!prod", app(1, a, b), cap=2)
test(b"2!-2prod", app(1, b, a))
test(b"3 0 1 0 three", app(4, a, b, a))
test(b"2@!prod", cap=1)
for bad in (b"", b"0", b"1", b"1!ind", b"2!!box", b"1!Box", b"0bool", b"2!!fun",
            b"2!!prodX", b"2!!prod\x00", b"1#box", b"1-0box", b"0three", b"V"*80):
    test(bad)
for payload in (b"0ind", b"1@box", b"2@!prod", b"3 0 1 0 three"):
    for n in range(len(payload)):
        test(payload[:n])
# Use a published result as an operand, then publish an alias.
ctx[14] = 5
space = (word * 5)()
box = app(3, a)
assert extend(b"1@box", 5, ctx, space, 3) == box
assert extend(b"2!!prod", 7, ctx, space, 3) == app(1, box, box)
assert extend(b"1 0box", 6, ctx, space, 3) == box
assert slots[:] == [a, b, box, app(1, box, box), box] and ctx[13] == 5
assert not extend(b"0ind", 4, ctx, space, 3)
slots[2:], ctx[13], ctx[14] = [0xfeed, 0xaced, 0x3344], 2, 2
# The common b operation handles primitives and installed operators.
ctx[14] = 5
space = (word * 5)()
for payload in [b"0", b"0boolX", b"0Bool", b"0bool\0", b"2!!fu", b"2!!funX",
                b"1@fun", b"2#!fun", b"0fun", b"2@!bool", b"0unknown", b"2!!prodX"]:
    assert not bfull(payload, len(payload), ctx, space, 3)
    assert ctx[13] == 2 and slots[2] == 0xfeed
assert bfull(b"0bool", 5, ctx, space, 3) == b
assert bfull(b"0ind", 4, ctx, space, 3) == app(0) != 2
result = fun(app(0), b)
assert bfull(b"2!@fun", 6, ctx, space, 3) == result
assert slots[:] == [a, b, b, app(0), result] and ctx[13] == 5
assert not bfull(b"0bool", 5, ctx, space, 3)
slots[2:], ctx[13], ctx[14] = [0xfeed, 0xaced, 0x3344], 2, 2
# Leave space for only the argument list, then no room for the stamp pair.
while ctx[5] < 63:
    assert intern(ctx, 1 << 62 | (100 + ctx[5]) << 31)
test(b"2@@prod")
assert ctx[5] == 64
print("PASS: linked x86 type application, malformed counts, truncations, aliases and exhaustion")
