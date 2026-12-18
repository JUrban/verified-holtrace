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
for pair in examples:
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
