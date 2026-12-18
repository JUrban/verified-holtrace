"""Call the A witness check after resolving both backward references."""
import ctypes as ct
import random

u64 = ct.c_uint64
witness = ct.CDLL("build/witness.so").ht_witness
witness.argtypes = [ct.POINTER(u64), u64, u64]
witness.restype = u64
ctx = (u64 * 60)()
records = (u64 * 16)()
slots = (u64 * 8)()
cells = (u64 * 9)()
ends = (u64 * 6)(0, 1, 3, 5, 6, 9)
for offset, array in [(64, records), (120, slots), (184, cells), (200, ends)]:
    ctx[offset // 8] = ct.addressof(array)
rng = random.Random(305119)


def check(i, j, expected):
    before = [bytes(a) for a in (ctx, records, slots, cells, ends)]
    result = witness(ctx, i, j)
    assert result == expected, (i, j, result, expected)
    assert before == [bytes(a) for a in (ctx, records, slots, cells, ends)]


# The singleton intervals represent earlier closed sequents. The other
# intervals contain hypotheses, regardless of the shape of the conclusion.
for _ in range(500):
    for j in range(len(slots)):
        slots[j] = rng.randrange(1, 9) << 32 | rng.randrange(1, 17)
    for k in range(len(records) // 2):
        tag = rng.randrange(4)
        records[2*k] = tag << 62 | rng.randrange(1, 9) << 31 | rng.randrange(1, 9)
    for k in range(len(cells)):
        cells[k] = rng.randrange(len(slots))
    for i in range(len(ends)-1):
        packed = slots[cells[ends[i+1]-1]]
        key = records[2*((packed >> 32)-1)]
        for j in range(len(slots)):
            check(i, j, ends[i+1] == ends[i]+1 and key >> 62 == 2
                  and (key >> 31) & 0x7fffffff == slots[j] >> 32)

# The predicate is the function, never the argument. Its slot can alias
# another slot of the same term. A free variable is allowed in the witness.
slots[0], slots[1], slots[2] = 3 << 32 | 1, 1 << 32 | 2, 2 << 32 | 3
slots[3] = slots[1]
cells[0] = cells[2] = cells[5] = 0
records[4] = 2 << 62 | 1 << 31 | 2
check(0, 1, True)
check(3, 3, True)
check(0, 2, False)
check(1, 1, False)
records[4] ^= 1 << 62
check(0, 1, False)
print("PASS: A witness, earlier sequents, hypotheses, predicate identity, tags and aliases")

# Exercise the operand decoder and witness check as a single subroutine.
# Reconstruct just the data read from the archive and graph of box.50.
lib = ct.CDLL("build/ahead.so")
ahead = lib.test_ahead
ahead.argtypes = [ct.c_char_p, u64, ct.POINTER(u64), ct.POINTER(u64)]
ahead.restype = u64
classes = (ct.c_ubyte * 512).in_dll(lib, "ht_class_data")
ctx[144 // 8] = ct.addressof(classes)
ctx[104 // 8], ctx[128 // 8], ctx[176 // 8] = 5, 5, 1
slots[3], slots[4] = 4 << 32 | 3, 5 << 32 | 1
records[8] = 2 << 62 | 4 << 31 | 2
cells[0] = 4
out = (u64 * 4)()


def header(payload, want):
    before = [bytes(a) for a in (ctx, records, slots, cells, ends, classes)]
    ok = ahead(payload, len(payload), ctx, out)
    assert bool(ok) == bool(want) and ok in (0, 1), (payload, ok, want)
    if want:
        assert tuple(out) == want, (payload, list(out), want)
    assert before == [bytes(a) for a in (ctx, records, slots, cells, ends, classes)]


with open("tests/box.50", "rb") as f:
    payload, = [line[1:-1] for line in f if line.startswith(b"A")]
header(payload, (2, 3, 0, len(b"]box]pack]unpack]A]")))
# The descriptor is deliberately passed on, even if it is absent or invalid.
header(b"#@!", (2, 3, 0, 0))
header(b"#@!xxx", (2, 3, 0, 3))
for bad in [b"", b"#", b"#@", b"^@!", b"#!", b"#^!", b"##!", b"#@@", b"#@-0", b"#@" + b"V"*80]:
    header(bad, None)
ctx[176 // 8] = 2
header(b"#@@", (2, 3, 0, 0))
header(b"#@!", None)
header(b"2 3 0 ]", (2, 3, 0, 1))
print("PASS: A operands from box.50, truncations, incorrect references, descriptor boundary")

# Linked operand, proof and descriptor reader. Rejection may write a
# prefix of the caller's scratch array, but cannot update the stores.
aread = ct.CDLL("build/aread.so").test_aread
aread.argtypes = [ct.c_void_p, u64, ct.POINTER(u64), ct.POINTER(u64), u64, ct.POINTER(u64)]
aread.restype = u64


ordered = ct.CDLL("build/ordered.so").ht_ordered
ordered.argtypes, ordered.restype = [ct.c_void_p, u64], u64


def read(raw, cap, fields=None):
    rows = (u64 * (2*cap + 2))()
    tmp = ct.cast(ct.byref(rows, 8), ct.POINTER(u64))
    src = ct.create_string_buffer(raw)
    before = [bytes(a) for a in (ctx, records, slots, cells, ends, classes, src)]
    result = aread(src, len(raw), ctx, tmp, cap, out)
    assert rows[0] == rows[-1] == 0
    assert before == [bytes(a) for a in (ctx, records, slots, cells, ends, classes, src)]
    assert result == (len(fields) if fields else 0), (raw, fields, result)
    if fields:
        descriptor = b"]" + b"]".join(fields) + b"]"
        assert raw.endswith(descriptor)
        assert tuple(out[:3]) == (2, 3, len(descriptor))
        pos = len(raw) - len(descriptor) + 1
        for i, field in enumerate(fields):
            assert rows[1 + 2*i:3 + 2*i] == [ct.addressof(src) + pos, len(field)]
            pos += len(field) + 1
        args = fields[3:]
        before = bytes(rows), bytes(src)
        assert ordered(ct.byref(rows, 56), len(args)) == (args == sorted(set(args)))
        assert before == (bytes(rows), bytes(src))


box = [b"box", b"pack", b"unpack", b"A"]
suffix = payload[3:]
read(b"#@!" + suffix, 4)  # second theorem has hypotheses
read(b"#@@" + suffix, 4, box)
read(b"2 3 0 " + suffix, 4, box)
ctx[176 // 8] = 1
read(payload, 4, box)
read(b"-3-2-1" + suffix, 12, box)
for cap in range(4):
    read(payload, cap)
for cut in range(3 + len(b"]box]pack]unpack")):
    read(payload[:cut], 6)
for bad in (b"^@!", b"#!", b"#^!", b"##!", b"#@@", b"#@-0", b"#@!" + b"\x00"):
    read(bad + suffix, 8)
for bad in (b"", b"]", b"]x]y]", b"]x]y]z", b"]x]]z]", b"x]y]z]", b"]x]y]z]]"):
    read(b"#@!" + bad, 4)
for args in ([], [b"A"], [b"A", b"A"], [b"XY", b"X"], [b"X", b"XY"],
             [b"A", b"B", b"A"], [b"A", b"B", b"C"], [b"A", b"C", b"B"],
             [b"\x00", b"\x7f", b"\x80", b"\xff"], [b"A"*2000 + b"B", b"A"*2000 + b"C"]):
    fields = box[:3] + args
    read(b"#@!]" + b"]".join(fields) + b"]", len(fields), fields)
for _ in range(500):
    args = [rng.randbytes(rng.randrange(1, 21)).replace(b"]", b"!") for _ in range(rng.randrange(12))]
    for params in (args, sorted(args), sorted(args + args[:1])):
        fields = box[:3] + params
        read(b"#@!]" + b"]".join(fields) + b"]", len(fields), fields)
print("PASS: linked A operands, closed witness, descriptor and strict byte order on parameters")

# Supply box.50's type keys and term-slot types for the linked A path.
# Slot two denotes A -> A. Predicate slot three has type (A -> A) -> bool.
intro = ct.CDLL("build/aintro.so").test_aintro
intro.argtypes, intro.restype = aread.argtypes, u64
tyslots = (u64 * 5)(1, 2, 3, 4, 5)
tykeys = (u64 * 10)()
tykeys[2] = 1 << 62 | 1 << 31
for r, (left, right) in enumerate([(2, 2), (3, 1), (3, 4)]):
    tykeys[4+2*r] = 2 << 62 | left << 31 | right
ctx[32 // 8], ctx[96 // 8] = ct.addressof(tykeys), ct.addressof(tyslots)
slots[3] = 4 << 32 | 4


def accept(raw, expected, k=4):
    rows = (u64 * (2*k + 2))()
    tmp = ct.cast(ct.byref(rows, 8), ct.POINTER(u64))
    src = ct.create_string_buffer(raw)
    arrays = (ctx, records, slots, cells, ends, classes, src, tyslots, tykeys)
    before = [bytes(a) for a in arrays]
    ok = intro(src, len(raw), ctx, tmp, k, out)
    assert rows[0] == rows[-1] == 0
    assert before == [bytes(a) for a in arrays]
    assert ok == expected, (raw, expected, ok)
    if ok:
        assert tuple(out) == (2, 3, len(suffix), 4)


accept(payload, 1)
accept(b"2 3 0 " + suffix, 1)
accept(payload, 0, 3)
for short in b"!@$%":
    accept(bytes([short]) + payload[1:], 0)
for i in [1, 2, 3, 5]:
    slots[3] = 4 << 32 | i
    accept(payload, 0)
slots[3] = 4 << 32 | 4
tykeys[0] = 1
accept(payload, 0)
tykeys[0] = 0
for short in [b"#@!", b"#!@" + suffix, b"##!" + suffix, payload[:-1]]:
    accept(short, 0)
print("PASS: A descriptor, witness, predicate type tag, domain ID and Boolean result")

# Use the actual variables, binding structure, equality type, term slots
# and witness of box.50 through its first A. The parameter check extends
# the internal graph while keeping every wire slot unchanged.
join = ct.CDLL("build/ajoin.so").test_ajoin
join.argtypes, join.restype = aread.argtypes, u64
namekeys = (u64 * 8)(ord("A"), 0, ord("x"), 0, 2 << 8 | ord("v"), 0, ord("B"), 0)
keys = (u64 * 30)()
heads = (u64 * 16)()
ctx[0] = ct.addressof(namekeys)
ctx[4:8] = ct.addressof(keys), 5, 15, ct.addressof(heads)
for i in range(5):
    key = tykeys[2*i]
    h = (key * 0x61C88647 >> 32) & 15
    keys[2*i:2*i+2] = key, heads[h]
    heads[h] = i+1
for i, (tag, a, b) in enumerate([(0, 3, 2), (3, 1, 1), (1, 0, 3), (2, 3, 2), (2, 4, 2)]):
    records[2*i] = tag << 62 | a << 31 | b
    slots[i] = (i+1) << 32 | [2, 3, 5, 4, 1][i]


def joined(raw, expected, k=5, run=join):
    src = ct.create_string_buffer(raw)
    scratch = (u64 * (3*k + 2))()
    tmp = ct.cast(ct.byref(scratch, 8), ct.POINTER(u64))
    arrays = (records, slots, cells, ends, classes, src, tyslots, namekeys)
    before = [bytes(a) for a in arrays]
    ok = run(src, len(raw), ctx, tmp, k, out)
    assert scratch[0] == scratch[-1] == 0
    assert before == [bytes(a) for a in arrays]
    assert ok == expected, (raw, expected, ok)
    if ok:
        assert tuple(out) == (2, 3, 6, 1)
        assert keys[10] == 2 << 62 | 2 << 31 | 1
        assert ctx[5] == 6 and scratch[2*k+1] == 2
        for i, field in enumerate(box):
            assert ct.string_at(scratch[1+2*i], scratch[2+2*i]) == field


joined(payload, 1, 4)
joined(b"2 3 0 " + suffix, 1)
joined(b"-3-2-1" + suffix, 1)
joined(payload, 0, 3)
for cut in range(len(payload)):
    joined(payload[:cut], 0)
for raw in [b"#!@" + suffix, b"##!" + suffix, payload[:-2], payload+b"A]", payload+b"B]",
            payload[:-2]+b"B]", payload[:-2]+b"Z]", payload[:-2]+b"B]A]"]:
    joined(raw, 0)
# The complete guard also reads the operator directory and two
# declaration-name rows. It returns box's new operator index.
guard = ct.CDLL("build/acheck.so").test_acheck
guard.argtypes, guard.restype = aread.argtypes, u64
ind, pack, unpack = map(ct.create_string_buffer, [b"ind", b"pack", b"unpack"])
ops = (u64 * 4)(ct.addressof(ind), 3, 0, 1)
pins = (u64 * 12)()
pins[:2] = ct.addressof(pack), 4
pins[6:8] = ct.addressof(unpack), 6
ctx[47:49] = ct.addressof(pins), 2
ctx[57:59] = ct.addressof(ops), 1
ctx_before = bytes(ctx)
joined(payload, 3, 4, guard)
for raw in [payload.replace(b"box", b"ind"), payload.replace(b"box", b"bool"),
            payload.replace(b"pack", b"pock"), payload.replace(b"unpack", b"pack"),
            payload.replace(b"pack]unpack", b"unpack]pack"), payload+b"B]",
            payload[:-1], payload[:-2]+b"Z]", b"#!@" + suffix]:
    joined(raw, 0, run=guard)
assert bytes(ctx) == ctx_before
ctx[48] = 1
joined(payload, 0, run=guard)
ctx[48] = 2
print("PASS: linked A guard including both constant keys, operator and pinned indices")
# Make B a known type. This exercises the check against the actual term,
# after both ordered names have been resolved successfully.
keys[12] = 1 << 62 | 4 << 31
h = (keys[12] * 0x61C88647 >> 32) & 15
keys[13], heads[h], ctx[5] = heads[h], 7, 7
joined(payload+b"B]", 0)
joined(payload[:-2]+b"B]", 0)
joined(payload[:-2]+b"B]A]", 0)
ends[1] = 2
joined(payload, 0)
ends[1] = 1
records[2] = 2 << 62 | 1 << 31 | 1  # free occurrences of x
joined(payload, 0)
records[2] = 3 << 62 | 1 << 31 | 1
print("PASS: A payload to closed predicate, witness and exact parameter type on box.50")

# Leave B present. Add the private marker, then run the guard and
# constructor with precisely enough room for box's three stamp arrows,
# two application nodes and two function schemes.
types = ct.CDLL("build/atypes.so").test_atypes
types.argtypes, types.restype = aread.argtypes, u64
keys[14] = 1
h = (keys[14] * 0x61C88647 >> 32) & 15
keys[15], heads[h], ctx[5], ctx[59] = heads[h], 8, 8, 8
src = ct.create_string_buffer(payload)
scratch = (u64 * 12)()
result = (u64 * 6)()
for attempt in range(2):
    rep = types(src, len(payload), ctx, scratch, 4, result)
    assert rep == 15 and list(result) == [11, 13, 14, 3, 1, ct.addressof(scratch)]
    assert ctx[5] == ctx[6] == 15
    for i, (x, y) in enumerate([(1, 1), (1, 9), (1, 10), (11, 6), (8, 12), (3, 13), (13, 3)]):
        assert keys[16 + 2*i] == 2 << 62 | x << 31 | y
assert not types(src, len(payload)-1, ctx, scratch, 4, result)
assert list(tyslots) == [1, 2, 3, 4, 5]
assert ctx[48] == 2 and ctx[58] == 1
print("PASS: A guard through stamp, applied type and both schemes, no new slots")

# Install the two rows with the same registers used above. A full
# directory must reject without consuming either manifest key.
insert = ct.CDLL("build/atypes.so").test_ainsert
insert.argtypes, insert.restype = aread.argtypes, u64
live = (u64 * 62)(*ctx)
directory = (u64 * 10)(0xABC, *([0]*8), 0xDEF)
directory[5:9] = ops
pairs = (u64 * 10)(0xABC, *([0]*8), 0xDEF)
live[57] = ct.addressof(directory) + 40
live[60:62] = ct.addressof(pairs) + 72, 1
snapshot = bytes(live), bytes(directory), bytes(pairs)
assert not insert(src, len(payload), live, scratch, 4, result)
assert snapshot == (bytes(live), bytes(directory), bytes(pairs))
live[61] = 2
for bad in (payload[:-1], payload.replace(b"box", b"bool"), payload.replace(b"pack", b"lack"),
            payload[:-2]+b"B]", b"#!@" + suffix):
    before = bytes(live), bytes(directory), bytes(pairs)
    assert not insert(bad, len(bad), live, scratch, 4, result)
    assert before == (bytes(live), bytes(directory), bytes(pairs))
# Fail independently on each of the seven allocations. The type pool
# may grow before rejection. Neither directory may publish a partial row.
for capacity in range(8, 15):
    limited = (u64 * 62)(*live)
    store, links = (u64 * (2*capacity))(), (u64 * 16)()
    for i in range(8):
        key = keys[2*i]
        bucket = (key * 0x61C88647 >> 32) & capacity
        store[2*i:2*i+2] = key, links[bucket]
        links[bucket] = i+1
    limited[4:8] = ct.addressof(store), 8, capacity, ct.addressof(links)
    before = list(limited)
    assert not insert(src, len(payload), limited, scratch, 4, result)
    before[5] = capacity
    assert list(limited) == before and snapshot[1:] == (bytes(directory), bytes(pairs))
assert insert(src, len(payload), live, scratch, 4, result) == 1
assert live[47:50] == [ct.addressof(pins)+96, 0, 2]
assert live[57:62] == [ct.addressof(directory)+8, 2, 8, ct.addressof(pairs)+8, 2]
assert directory[1:5] == [*scratch[:2], 1, 11] and directory[5:9] == list(ops)
assert pairs[1:9] == [*scratch[2:4], 3, 14, *scratch[4:6], 13, 15]
assert directory[0] == pairs[0] == 0xABC and directory[-1] == pairs[-1] == 0xDEF
ct.memset(scratch, 0, ct.sizeof(scratch))
assert ct.string_at(pairs[1], pairs[2]) == b"pack"
assert ct.string_at(pairs[5], pairs[6]) == b"unpack"
# Resolve the next line of box.50 through the just-published row.
bfull = ct.CDLL("build/bfull.so").test_bfull
bfull.argtypes, bfull.restype = aread.argtypes[:5], u64
grown = (u64 * 6)(*tyslots)
live[12:15] = ct.addressof(grown), 5, 6
for bad in (b"0box", b"2!!box", b"1$Box"):
    assert not bfull(bad, len(bad), live, scratch, 4)
assert bfull(b"1$box", 5, live, scratch, 4) == 13 and grown[5] == 13
print("PASS: A installation, directory saturation and next b record of box.50")

lookup = ct.CDLL("build/atypes.so").ht_bijlookup
lookup.argtypes, lookup.restype = [ct.c_char_p, u64, ct.c_void_p, u64], u64
for name, want in [(b"pack", 14), (b"unpack", 15), (b"pacK", 0), (b"unpack!", 0), (b"box", 0)]:
    assert lookup(name, len(name), live[60], 2*(live[58]-1)) == want
names = [ct.create_string_buffer(bytes([i])+b"x"*4096) for i in range(70)]
table = (u64 * (4*len(names)))()
for i, key in enumerate(names):
    table[4*i:4*i+4] = ct.addressof(key), 4097, i*17, i+1
for i, key in enumerate(names):
    assert not lookup(key, 4097, table, i)
    assert lookup(key, 4097, table, i+1) == i+1
    assert lookup(key, 4097, table, 70) == i+1
assert not lookup(b"x"*4097, 4097, table, 70)
print("PASS: exact abstraction and representation lookup, long shared suffixes and directory bounds")

# Use both polymorphic symbols with A := bool. Mutating a repeated
# occurrence, using the other direction, or substituting the private
# marker for the variable must fail.
use = ct.CDLL("build/bijuse.so").test_bijuse
use.argtypes, use.restype = [ct.c_char_p, u64, ct.c_void_p, u64], u64
extra = [(1, 1), (11, 16), (8, 17), (16, 18), (18, 16), (3, 18), (8, 1),
         (11, 22), (8, 23), (8, 8), (25, 24), (24, 25), (16, 13)]
store = (u64 * (2*(15+len(extra))))(*keys)
for i, (x, y) in enumerate(extra, 15):
    store[2*i] = 2 << 62 | x << 31 | y
live[4:7] = ct.addressof(store), len(store)//2, len(store)//2
for name, good in [(b"pack", [14, 19]), (b"unpack", [15, 20]), (b"pack!", []), (b"Box", [])]:
    for i in range(1, live[5]+1):
        assert use(name, len(name), live, i) == (i in good), (name, i)
live[58] = 1
assert not use(b"pack", 4, live, 14)
print("PASS: type instances of installed bijections, inconsistent bindings and private marker")
