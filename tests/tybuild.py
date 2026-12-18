"""Compare the internal type interner and right fold with exact packed keys."""
import ctypes as ct
import random

lib = ct.CDLL("build/tybuild.so")
word = ct.c_uint64
ptr = ct.POINTER(word)
lib.test_tybuild.argtypes = [ptr, word]
lib.test_tybuild.restype = word
lib.test_tychain.argtypes = [ptr, ptr, word]
lib.test_tychain.restype = word
lib.test_tystamp.argtypes = [ptr, word, word]
lib.test_tystamp.restype = word
lib.test_ascheme.argtypes = [ptr, word, word, word, word, ptr]
lib.test_ascheme.restype = word
rng = random.Random(738716)


def run(cap, marker_first=False):
    # The mask is cap for these tests. A power of two forces two buckets.
    records = (word * (2 * cap))()
    heads = (word * (1 << 24))()
    ctx = (word * 19)(*[rng.getrandbits(64) for _ in range(19)])
    ctx[4:8] = ct.addressof(records), 0, cap, ct.addressof(heads)
    initial = list(ctx)
    ids = {}
    links = {}

    def insert(k):
        if k not in ids and len(ids) < cap:
            i = len(ids) + 1
            h = k * 0x61C88647 >> 32 & cap
            assert list(records[2*i-2:2*i]) == [k, links.get(h, 0)]
            links[h] = ids[k] = i
        return ids.get(k, 0)

    def verify(got, expected):
        assert got == expected
        initial[5] = len(ids)
        assert list(ctx) == initial
        assert all(heads[h] == i for h, i in links.items())
        return got

    def node(k):
        return verify(lib.test_tybuild(ctx, k), insert(k))

    def chain(xs):
        a = (word * len(xs))(*xs)
        got = lib.test_tychain(ctx, a, len(xs))
        key = insert(0)
        for x in reversed(xs):
            if key == 0:
                break
            key = insert((2 << 62) + (x << 31) + key)
        assert list(a) == xs
        return verify(got, key)

    def stamp(n):
        got = lib.test_tystamp(ctx, b, n)
        k = b
        for _ in range(n):
            k = insert((2 << 62) + (b << 31) + k)
            if not k:
                break
        return verify(got, k)

    if marker_first:
        node(1)
    b = chain([])
    assert node(0) == b
    if not b:
        return
    assert stamp(0) == b
    marker = node(1)
    if not marker:
        assert cap == 1 and not chain([b]) and chain([]) == b
        return
    assert stamp(2) == chain([b, b])
    stamps = [chain([b]*i) for i in range(36)]
    assert [stamp(i) for i in range(36)] == stamps

    def schemes(st, params, rep):
        out = (word * 3)()
        got = lib.test_ascheme(ctx, st, params, marker, rep, out)

        def arrow(x, y):
            return insert((2 << 62) + (x << 31) + y) if x and y else 0

        ty = arrow(marker, arrow(st, params))
        absfn = arrow(rep, ty)
        repfn = arrow(ty, rep) if absfn else 0
        verify(got, repfn)
        if got:
            assert list(out) == [st, ty, absfn]
        return got

    usable = [x for x in stamps if x]
    if cap >= 37:
        # Exactly 37 IDs are live. Each of these four new arrows is
        # distinct. Capacities 37 through 40 fail at successive calls.
        assert bool(schemes(stamps[3], b, b)) == (cap >= 41)
        assert ctx[5] == min(cap, 41)
    for _ in range(120):
        st, params, rep = rng.choices(usable, k=3)
        assert schemes(st, params, rep) == schemes(st, params, rep)
    for i in range(1500):
        xs = rng.choices(usable, k=rng.randrange(6))
        app = [marker, rng.choice(usable), *xs]
        result = chain(app)
        assert result == chain(app)
        if result:
            usable.append(result)
    assert ctx[5] == cap and chain([]) == b and node(1) == marker
    for k, i in ids.items():
        assert records[2*i-2] == k
    assert chain([b] * 10000) == stamp(2**64 - 1) == 0


for size in (0, 1, 2, 15, 37, 38, 39, 40, 41, 127, 4096):
    run(size)
    run(size, True)
print("PASS: internal types, stamps, nested applications, bijection schemes, collisions, exhaustion and wire slot isolation")
