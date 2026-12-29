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
vname, cname = symbol(b"v"), symbol(b"c")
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

intern = ct.CDLL("build/avector.so").test_avector
intern.argtypes = resolve.argtypes
intern.restype = word


def exercise(cap):
    # Both hashes use the context's capacity as a mask. With cap a power
    # of two this puts the whole table in at most two chains.
    table = (word * (2*cap))()
    heads = (word * (cap+1))()
    state = (word * 19)(*[rng.getrandbits(64) for _ in range(19)])
    state[0] = ct.addressof(nb)
    state[4:8] = ct.addressof(table), n, cap, ct.addressof(heads)
    indices = {}
    links = [0]*(cap+1)
    records = []

    def node(k):
        if k not in indices and len(indices) < cap:
            h = (k*0x61C88647 >> 32) & cap
            records.extend([k, links[h]])
            indices[k] = links[h] = len(indices)+1
        return indices.get(k, 0)

    for i, key in enumerate(types[::2]):
        assert node(key) == i+1
    table[:2*n] = records
    heads[:] = links

    def check(args):
        data = [ct.create_string_buffer(v) for v in args]
        rows = (word * (2*len(args)))()
        for i, v in enumerate(data):
            rows[2*i:2*i+2] = ct.addressof(v), len(args[i])
        buf = (word * (len(args)+2))(*([2**64-1]*(len(args)+2)))
        prior = list(state)
        before = bytes(rows)
        got = intern(state, rows, len(args), ct.byref(buf, 8))
        expected = 0
        if args != sorted(set(args)):
            assert all(i == 2**64-1 for i in buf)
        elif all(v in type_ids for v in args):
            assert buf[1:-1] == [type_ids[v] for v in args]
            expected = node(0)
            for v in reversed(args):
                if not expected:
                    break
                expected = node(2 << 62 | type_ids[v] << 31 | expected)
        prior[5] = len(indices)
        assert before == bytes(rows) and buf[0] == buf[-1] == 2**64-1
        assert got == expected and list(state) == prior
        assert table[:len(records)] == records and list(heads) == links

    check([])
    check([b"A", b"A"])
    check([b"B", b"A"])
    check([b"A", b"B", b"missing"])
    check([b"A", b"B", b"BA"])
    check([b"A", b"B", b"BA"])
    check(sorted(type_ids))
    for _ in range(120):
        args = rng.sample(list(type_ids), rng.randrange(8))
        check(args)
        check(sorted(args))
    assert list(nb) == names


for capacity in (n, n+1, 2048):
    exercise(capacity)
print("PASS: ordered parameter types, exact hash chains, partial exhaustion and interning")

validate = ct.CDLL("build/aparam.so").test_aparam
validate.argtypes = resolve.argtypes + [word]
validate.restype = word


def check_predicates():
    cap = 4095
    table = (word * (2*cap))()
    heads = (word * (cap+1))()
    ct.memmove(table, tb, ct.sizeof(tb))
    for j in range(n):
        h = (types[2*j] * 0x61C88647 >> 32) & cap
        table[2*j+1], heads[h] = heads[h], j+1
    store = (word * 10000)()
    slots = (word * 1000)()
    state = (word * 19)()
    state[0] = ct.addressof(nb)
    state[4:9] = ct.addressof(table), n, cap, ct.addressof(heads), ct.addressof(store)
    state[15] = ct.addressof(slots)
    nodes = {}

    def add(tag, left, right):
        key = tag << 62 | left << 31 | right
        if key not in nodes:
            store[2*len(nodes)] = key
            nodes[key] = len(nodes)+1
        return nodes[key]

    def predicate(j, used, closed):
        # The variables occur only inside the predicate. An unused
        # binder and the argument supplied to it both carry the type.
        z = add(0, vname, 1)
        body = z
        for v in used:
            x = add(0, vname, type_ids[v])
            body = add(2, add(3, x, body), add(0, cname, type_ids[v]))
        tm = add(3, z, body) if closed else body
        slots[j] = tm << 32 | 1

    def check(j, vs, expected):
        strings = [ct.create_string_buffer(v) for v in vs]
        rows = (word * (len(vs)*2))()
        for i, v in enumerate(strings):
            rows[2*i:2*i+2] = ct.addressof(v), len(vs[i])
        out = (word * len(vs))()
        got = validate(state, rows, len(vs), out, j)
        assert bool(got) == expected
        if got:
            for v in vs:
                key = table[2*got-2]
                assert key >> 31 == 1 << 32 | type_ids[v]
                got = key & (2**31-1)
            assert got == 1

    predicate(0, [], True)
    check(0, [], True)
    check(0, [b"A"], False)
    for j in range(1, 200):
        used = rng.sample(list(type_ids), rng.randrange(1, 7))
        vs = sorted(used)
        predicate(2*j-1, used, True)
        predicate(2*j, used, False)
        check(2*j-1, vs, True)
        check(2*j, vs, False)
        check(2*j-1, vs[:-1], False)
        check(2*j-1, vs + vs[-1:], False)
        check(2*j-1, vs[::-1], len(vs) == 1)
        extra = next(v for v in type_ids if v not in vs)
        check(2*j-1, sorted(vs+[extra]), False)
        check(2*j-1, [b"missing"], False)
    assert list(nb) == names


check_predicates()
print("PASS: descriptor names to predicate slots, strict order, closure and exact coverage")
