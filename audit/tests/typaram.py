"""Type operands in wire order, checked at inaccessible page boundaries."""
import ctypes as ct
import mmap
import random

word = ct.c_uint64
ptr = ct.POINTER(word)
lib = ct.CDLL("build/typaram.so")
decode = lib.test_typaram
decode.argtypes = [ct.c_void_p, word, ptr, ct.c_void_p, word, ptr]
decode.restype = word
classes = (ct.c_ubyte * 512).in_dll(lib, "ht_class_data")
ctx = (word * 19)()
out = (word * 3)()
header = ct.CDLL("build/tyread.so").test_tyread
header.argtypes = decode.argtypes
header.restype = word
protect = ct.CDLL(None).mprotect
protect.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_int]
page = mmap.PAGESIZE
maps = []


def guard():
    # Keep the mapping live, including an inaccessible trailing page.
    memory = mmap.mmap(-1, 2 * page)
    maps.append(memory)
    end = ct.addressof(ct.c_char.from_buffer(memory)) + page
    assert protect(end, page, 0) == 0
    return end


end, top, ceiling = guard(), guard(), guard()
ctx[18] = ct.addressof(classes)
rng = random.Random(772093)
digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUV"
short = b"!@#$%^&*()"


def magnitude(x):
    return (magnitude(x >> 5) if x >= 32 else b"") + digits[x % 32:x % 32 + 1]


def attempt(payload, n, slots, expected=None, *, combined=False, cap=None):
    if not combined:
        attempt(magnitude(n) + b" " + payload, n, slots, expected, combined=True)
        if expected is not None and n:
            attempt(magnitude(n) + b" " + payload, n, slots, combined=True, cap=n - 1)
    assert max(len(payload), 8 * n + 8, 8 * len(slots)) <= page
    start, dest = end - len(payload), top - 8 * n
    ctx[12], ctx[13] = ceiling - 8 * len(slots), len(slots)
    table = (word * len(slots))(*slots)
    ct.memmove(ctx[12], table, ct.sizeof(table))
    ct.memmove(start, payload, len(payload))
    ct.memset(dest - 8, 255, 8 * n + 8)
    before = bytes(ctx)
    run = header if combined else decode
    ok = run(start, len(payload), ctx, dest, n if cap is None else cap, out)
    assert ok == int(expected is not None), (payload, n, slots, ok)
    assert bytes(ctx) == before and ct.string_at(start, len(payload)) == payload
    assert ct.string_at(ctx[12], ct.sizeof(table)) == bytes(table)
    assert word.from_address(dest - 8).value == 2**64 - 1
    if ok:
        ids, suffix = expected
        assert list((word * len(ids)).from_address(dest)) == ids
        assert out[:2] == [end - len(suffix), len(suffix)]
        assert not combined or out[2] == len(ids)


for bad in (b"", b"@", b"-1!", b"00!", b"2!", b"3!!", b"1 0V", b"1-2"):
    attempt(bad, 4, [1], combined=True)
attempt(b"1 0X", 4, [1], ([1], b"X"), combined=True)
attempt(b"2!!fun", 2, [9], ([9, 9], b"fun"), combined=True)
attempt(b"ind", 0, [], ([], b"ind"))
attempt(b"$box", 1, [1, 2, 3, 4, 5], ([2], b"box"))
attempt(b"!!", 2, [9], ([9, 9], b""))
attempt(b"0 1 prod", 2, [19, 3], ([19, 3], b"prod"))
attempt(b"!", 1, [])
for bad in (b"", b"@", b"-0", b"00", b"1", b"-2", b"V" * 64, b"-", b" "):
    attempt(b"!" + bad, 2, [1])
for _ in range(800):
    slots = [rng.randrange(1, 100000) for _ in range(rng.randrange(1, 301))]
    xs = rng.choices(range(len(slots)), k=rng.randrange(1, 65))
    parts = []
    for i in xs:
        d = len(slots) - 1 - i
        options = [magnitude(i) + b" ", b"-" + magnitude(d + 1) + b" "]
        if d < 10:
            options.append(short[d:d + 1])
        parts.append(rng.choice(options))
    suffix = rng.choice([b"prod", b"num", b"1", b"!", b""])
    payload = b"".join(parts)
    attempt(payload + suffix, len(xs), slots, ([slots[i] for i in xs], suffix))
    attempt(payload[:-len(parts[-1])], len(xs), slots)
print("PASS: type operands, aliases, empty lists, mixed references, suffix positions and protected pages")


class Magnitude(ct.Structure):
    _fields_ = [("count", word), ("left", word)]


arity = ct.CDLL("build/tyarity.so").ht_tyarity
arity.argtypes = [ct.c_void_p, word, ct.c_void_p, word]
arity.restype = Magnitude


def check_count(payload, cap, expected):
    start = end - len(payload)
    ct.memmove(start, payload, len(payload))
    got = arity(start, len(payload), ct.addressof(classes), cap)
    result = None if got.left == 2**64 - 1 else (got.count, got.left)
    assert result == expected, (payload, cap, result, expected)


for c in range(256):
    check_count(bytes([c]) + b"!" * 32, 32, (digits.index(c), 32) if c in digits else None)
for bad in (b"", b"!fun", b"@prod", b"-1name", b"00", b"01", b"2!", b"1 ", b"V"*80):
    check_count(bad, 2**61, None)
for n in list(range(60)) + [1023, 1024, 2000]:
    for separator in [b"", b" "]:
        name = magnitude(n) + separator + b"!" * n
        check_count(name, n, (n, n))
        if n:
            check_count(name, n-1, None)
            check_count(name[:-1], n, None)
print("PASS: arity digit guard, canonical numerals, capacity and remaining byte bounds")
