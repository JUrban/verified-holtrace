"""Exact names, types and repeated term IDs in A and D claims."""
import ctypes as ct

u64 = ct.c_uint64
ptr = ct.POINTER(u64)


class Example:
    """A small interned graph with the two equations for box[A]."""

    def __init__(self, a, r):
        self.ctx = (u64 * 62)()
        self.rows = (u64 * 8)()
        self.terms = (u64 * 96)()
        self.names = (u64 * (2*(2*len(a)+len(r)+16)))()
        self.ctx[0], self.ctx[8] = map(ct.addressof, (self.names, self.terms))
        self.raw = [ct.create_string_buffer(n) for n in (a, r)]
        self.first = ct.addressof(self.rows)
        self.second = self.first + 32
        self.rows[:] = ct.addressof(self.raw[0]), len(a), 3, 14, ct.addressof(self.raw[1]), len(r), 13, 15
        self.suffixes = {}
        self.count = 0
        self.a = self.var(b"va", 13)
        self.r = self.var(b"vr", 3)
        self.abs = self.var(b"c"+a, 14)
        self.rep = self.var(b"c"+r, 15)
        self.ra = self.app(self.rep, self.a)
        self.ara = self.app(self.abs, self.ra)
        self.ar = self.app(self.abs, self.r)
        self.rar = self.app(self.rep, self.ar)

    def put(self, key):
        self.terms[2*self.count] = key
        self.count += 1
        return self.count

    def var(self, name, ty):
        tail = 0
        for char in reversed(name):
            key = tail*256 + char
            tail = self.suffixes.setdefault(key, len(self.suffixes)+1)
            self.names[2*tail-2] = key
        return self.put(tail << 31 | ty)

    def app(self, f, x):
        return self.put(2 << 62 | f << 31 | x)


def check_app(g):
    peel = ct.CDLL("build/bijapp.so").test_bijapp
    peel.argtypes, peel.restype = [ptr, ct.c_void_p, u64, ptr], u64
    out = (u64 * 2)()
    for term, row, arg, ty in [(g.ara, g.first, g.ra, 14), (g.rar, g.second, g.ar, 15),
                               (g.ar, g.first, g.r, 14), (g.ra, g.second, g.a, 15)]:
        assert peel(g.ctx, row, term, out) == 1 and list(out) == [arg, ty]
        assert not peel(g.ctx, g.first+g.second-row, term, out)
        assert not peel(g.ctx, row, arg, out)
    for h in [g.var(b"v"+g.raw[0].raw[:-1], 14), g.put(1 << 62 | 1), g.ra]:
        assert not peel(g.ctx, g.first, g.app(h, g.a), out)
    g.rows[1] -= 1
    assert not peel(g.ctx, g.first, g.ara, out)
    g.rows[1] += 1


examples = [(b"pack", b"unpack"), (b"ABS_prod", b"REP_prod"),
            (b"A"+b"x"*4096, b"R"+b"x"*4096), (bytes(range(256)), b"\0")]
for pair in examples:
    check_app(Example(*pair))
print("PASS: A and D application heads, namespaces, long and binary names, argument and scheme IDs")


core = ct.CDLL("build/bijcore.so").test_bijcore
core.argtypes = [ptr, ct.c_void_p, ct.c_void_p, ct.c_char_p, u64, u64]
core.restype = u64
for pair in examples:
    g = Example(*pair)
    for left, right, first, second, name, alt in [
            (g.ara, g.a, g.first, g.second, b"a", b"r"),
            (g.rar, g.r, g.second, g.first, b"r", b"a")]:
        assert core(g.ctx, first, second, name, left, right) == 1
        assert not core(g.ctx, first, second, alt, left, right)
        assert not core(g.ctx, second, first, name, left, right)
        assert not core(g.ctx, first, first, name, left, right)
        for i in range(1, g.count+1):
            for j in range(1, g.count+1):
                assert core(g.ctx, first, second, name, i, j) == ((i, j) == (left, right))
        for index in (3, 7):
            g.rows[index] ^= 1
            assert not core(g.ctx, first, second, name, left, right)
            g.rows[index] ^= 1
        saved = g.terms[2*right-2]
        g.terms[2*right-2] = g.terms[2*g.var(b"c"+name, saved & 0x7fffffff)-2]
        assert not core(g.ctx, first, second, name, left, right)
        g.terms[2*right-2] = saved
print("PASS: A and D inverse checks, exact schemes, repeated argument and variable namespace")


law = ct.CDLL("build/bijlaw.so").test_bijlaw
law.argtypes, law.restype = core.argtypes, u64
for pair in examples:
    g = Example(*pair)
    for left, right, first, second, name, ty in [
            (g.ara, g.a, g.first, g.second, b"a", 13),
            (g.rar, g.r, g.second, g.first, b"r", 3)]:
        eq = g.put(1 << 62 | ty)
        root = g.app(g.app(eq, left), right)
        for i in range(1, g.count+1):
            for arg in (0, g.a, g.r):
                result = law(g.ctx, first, second, name, i << 32 | 1, arg)
                assert result == (i == root and arg in (0, right))
        g.terms[2*eq-2] |= 1 << 31
        assert not law(g.ctx, first, second, name, root << 32 | 1, right)
print("PASS: A and D equality roots, wrong predicate argument, select in place of equal")


claim = ct.CDLL("build/bijclaim.so").test_bijclaim
claim.argtypes, claim.restype = [ptr, ptr, u64, u64], u64


def build_claims(pair):
    g = Example(*pair)
    slots = (u64 * 8)()
    g.ctx[15] = ct.addressof(slots)
    x = g.var(b"vx", 2)
    identity = g.put(3 << 62 | x << 31 | x)
    eq = g.put(1 << 62 | 3)
    pred = g.app(eq, identity)
    slots[3] = pred << 32 | 4
    first = g.app(g.app(g.put(1 << 62 | 13), g.ara), g.a)
    inner = g.app(g.app(eq, g.rar), g.r)
    eq_bool = g.put(1 << 62 | 1)
    left = g.app(pred, g.r)
    second = g.app(g.app(eq_bool, left), inner)
    return g, slots, eq, pred, first, second, inner, eq_bool, left


for pair in examples:
    g, slots, eq, pred, first, second, inner, eq_bool, left = build_claims(pair)
    for wrong in [g.app(pred, g.a), g.app(g.abs, g.r), pred, g.ara]:
        g.app(g.app(eq_bool, wrong), inner)
    g.app(g.app(eq_bool, left), first)
    for direction, expected in enumerate([first, second]):
        for i in range(1, g.count+1):
            assert claim(g.ctx, g.rows, i << 32 | 1, direction) == (i == expected)
    slots[3] = eq << 32 | 4
    assert not claim(g.ctx, g.rows, second << 32 | 1, 1)
    assert claim(g.ctx, g.rows, first << 32 | 1, 0)
    slots[2] = pred << 32 | 4
    g.rows[2] = 2
    assert claim(g.ctx, g.rows, second << 32 | 1, 1)
print("PASS: both subset conclusions, wrong predicate or argument, saved slot and alias")


dlib = ct.CDLL("build/dread.so")
dread = dlib.test_dread
dread.argtypes, dread.restype = [ct.c_char_p, u64, ptr], u64
classes = (ct.c_ubyte * 512).in_dll(dlib, "ht_class_data")


def index(n):
    digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUV"
    out = b""
    while n:
        n, digit = divmod(n, 32)
        out = digits[digit:digit+1]+out
    return out or b"0"


def check_d(n, operand, distance=None):
    ctx = (u64 * 62)()
    ctx[18], ctx[49], ctx[58] = ct.addressof(classes), 1, n+1
    want = list(ctx)
    if distance is not None:
        want[49] = 3+distance
    assert dread(operand, len(operand), ctx) == (distance is not None), (n, operand, distance)
    assert list(ctx) == want


for count in [0, 1, 2, 9, 10, 11, 25, 34, 1025, 2**40+3]:
    for d, sym in enumerate(b"!@#$%^&*()"):
        check_d(count, bytes([sym]), d if d < count else None)
    for d in {*range(min(count, 36)), 0, count, 2**40}:
        check_d(count, b"-"+index(d+1), d if d < count else None)
        check_d(count, index(d), count-1-d if d < count else None)
    for bad in [b"", b"! ", b"!!", b"0#", b"00", b"-0", b"-01", b"-", b"0\n", b"V"*15]:
        check_d(count, bad)
print("PASS: newest-first D indices, ind exclusion, long distances and suffix rejection")


publish = ct.CDLL("build/bijpublish.so").test_bijpublish
publish.argtypes, publish.restype = [ptr, u64], u64


theorem = ct.CDLL("build/bijtheorem.so").test_bijtheorem
theorem.argtypes, theorem.restype = [ct.c_char_p, u64, ptr], u64


def check_publish(ctx, slot, valid, room=3, limit=2, raw=None):
    cells, ends = (u64*4)(2, 1, 81, 82), (u64*4)(0, 2, 91, 92)
    ctx[22:27] = 1, ct.addressof(cells), room, ct.addressof(ends), limit
    want, expect_cells, expect_ends = list(ctx), list(cells), list(ends)
    if valid:
        want[22], want[49] = 2, 0
        expect_cells[2], expect_ends[2] = slot, 3
    if raw is None:
        assert publish(ctx, slot) == valid
    else:
        assert theorem(raw, len(raw), ctx) == valid, (raw, slot, valid)
    assert (list(ctx), list(cells), list(ends)) == (want, expect_cells, expect_ends)


select = ct.CDLL("build/bijselect.so").test_bijselect
select.argtypes, select.restype = [ptr, u64], u64
for pair in examples:
    g, slots, _, _, first, second, *_ = build_claims(pair)
    slots[4:6] = first << 32 | 1, second << 32 | 1
    g.ctx[18], g.ctx[49] = ct.addressof(classes), 2
    g.ctx[60] = ct.addressof(g.rows)
    assert select(g.ctx, 4) and not select(g.ctx, 5)
    check_publish(g.ctx, 5, False)
    check_publish(g.ctx, 4, False, room=2)
    check_publish(g.ctx, 4, False, limit=1)
    check_publish(g.ctx, 4, True)
    g.ctx[16] = 6
    for direction, slot in enumerate([4, 5]):
        for key in [index(slot), b"-"+index(6-slot), b"@" if slot == 4 else b"!"]:
            g.ctx[49] = 2+direction
            for bad in [b"", b"6", b"-7", b"00", b" "+key, key+b"!", key+b"  ", key+b" 0",
                        key+b"\n", key+b"\x00", key+b"0", b"V"*15]:
                check_publish(g.ctx, slot, False, raw=bad)
            check_publish(g.ctx, slot, False, room=2, raw=key)
            check_publish(g.ctx, slot, False, limit=1, raw=key)
            check_publish(g.ctx, slot, True, raw=key)
            # Numeric references consume one optional separating space.
            g.ctx[49] = 2+direction
            check_publish(g.ctx, slot, key[-1:].isdigit(), raw=key+b" ")
    # A single matching pair among 34 declarations with other schemes.
    rows = (u64 * (8*34))()
    for i in range(34):
        rows[8*i:8*i+8] = g.rows
        rows[8*i+3] = 100+i
    g.ctx[58], g.ctx[60] = 35, ct.addressof(rows)
    for i in range(34):
        rows[8*i+3] = g.rows[3]
        for j in range(34):
            operand = index(33-j)
            assert dread(operand, len(operand), g.ctx)
            assert select(g.ctx, 5) == (i == j)
            assert not select(g.ctx, 4)
            check_publish(g.ctx, 4, False)
            check_publish(g.ctx, 5, i == j, raw=b"!")
        rows[8*i+3] = 100+i
print("PASS: pending A and 34-by-34 D row selection, native singleton claims, publication and capacity")
