"""Cross-check the assembly conditions on typed graphs and binder scopes."""
import ctypes as ct
import random

word = ct.c_uint64
table = word * 400000
check = ct.CDLL("build/seal.so").test_seal
check.argtypes = [ct.POINTER(word)]*3 + [word, word]
check.restype = word
mention = ct.CDLL("build/mention.so").test_mention
mention.argtypes = [ct.POINTER(word)]*2 + [word, word]
mention.restype = word
cover = ct.CDLL("build/acover.so").test_acover
cover.argtypes = check.argtypes
cover.restype = word


class Pool:
    def __init__(self):
        self.data = table()
        self.index = {}

    def add(self, tag, a, b):
        key = (tag << 62) | (a << 31) | b
        if key not in self.index:
            i = len(self.index)
            self.data[2*i] = key
            self.index[key] = i+1
        return self.index[key]

    def get(self, i):
        k = self.data[2*i-2]
        return k >> 62, (k >> 31) & 0x7fffffff, k & 0x7fffffff


types, terms = Pool(), Pool()
names = (word * 8)(ord('v'), 0, ord('c'), 0, ord('v'), 0, ord('c'), 0)
boolean, ind = (types.add(0, 0, i) for i in range(2))
a, b, c = (types.add(1, i, 0) for i in range(1, 4))
x, y, z = (terms.add(0, 1, i) for i in (a, b, boolean))
u = terms.add(0, 3, a)
k = terms.add(0, 2, a)


def fun(i, j):
    return types.add(2, i, j)


def app(i, j):
    return terms.add(2, i, j)


def lam(i, j):
    return terms.add(3, i, j)


def run(ty, tm):
    return check(types.data, terms.data, names, ty, tm)


assert not run(a, x)
assert run(a, k)
assert run(fun(a, a), lam(x, x))
assert not run(fun(a, a), lam(x, u))
assert not run(fun(a, b), lam(x, y))
assert run(fun(a, fun(b, a)), lam(x, lam(y, x)))
assert run(fun(a, fun(a, a)), lam(x, lam(x, x)))
# A bound variable in one operand stays free in its sibling.
assert not run(a, app(x, lam(x, x)))
assert not run(a, app(lam(x, x), x))
# A hidden type variable can occur in an unused binder or primitive.
assert not run(boolean, app(lam(x, z), k))
assert not run(boolean, lam(x, lam(z, z)))
assert not run(a, terms.add(1, 1, b))
assert run(a, terms.add(1, 0, ind))
assert run(fun(a, b), terms.add(1, 1, fun(b, a)))


def tyvars(i):
    tag, d, r = types.get(i)
    if tag == 2:
        return tyvars(d) | tyvars(r)
    return {i} if tag == 1 else set()


def tmvars(i):
    tag, d, r = terms.get(i)
    return tmvars(d) | tmvars(r) if tag >= 2 else tyvars(r)


def occurs(v, tm):
    return mention(types.data, terms.data, v, tm)


def parameters(vs, tm):
    # The stamp and marker add no variables to the abstract type.
    args = boolean
    for v in reversed(vs):
        args = fun(v, args)
    abstract = fun(ind, fun(fun(boolean, boolean), args))
    expected = run(abstract, tm) and all(occurs(v, tm) for v in vs)
    actual = cover(types.data, terms.data, names, args, tm)
    assert expected == actual
    return actual


# Hidden A occurs only at internal nodes in this closed bool -> bool
# predicate. Looking at just its result type loses the parameter.
hidden = lam(z, app(lam(x, z), k))
assert not run(fun(boolean, boolean), hidden)
assert parameters([a], hidden)
assert not parameters([], hidden)
assert not parameters([b], hidden)
assert not parameters([a, b], hidden)
assert not parameters([a], app(lam(x, z), k))
assert parameters([], lam(z, z))
assert not parameters([a], lam(z, z))


def accepts(i, allowed, bound):
    tag, d, r = terms.get(i)
    if tag == 2:
        return accepts(d, allowed, bound) and accepts(r, allowed, bound)
    if tag == 3:
        return accepts(d, allowed, bound | {d}) and accepts(r, allowed, bound | {d})
    return tyvars(r) <= allowed and (tag == 1 or names[2*d-2] != ord('v') or i in bound)


rng = random.Random(1988)
choices = [boolean, ind, a, b, c]
for _ in range(32):
    choices.append(fun(rng.choice(choices), rng.choice(choices)))


def tree(depth, env):
    if not depth or rng.randrange(3) == 0:
        if env and rng.randrange(2):
            return rng.choice(env)
        if rng.randrange(2):
            return terms.add(0, rng.randint(1, 4), rng.choice(choices))
        return terms.add(1, rng.randrange(2), rng.choice(choices))
    if rng.randrange(2):
        return app(tree(depth-1, env), tree(depth-1, env))
    v = terms.add(0, rng.choice([1, 3]), rng.choice(choices))
    return lam(v, tree(depth-1, env+[v]))


# Typing is a separate premise. Include ill-typed terms to vary the
# binding and type-variable checks independently of that premise.
for _ in range(10000):
    ty = rng.choice(choices)
    tm = tree(6, [])
    assert run(ty, tm) == accepts(tm, tyvars(ty), set())
    used = tmvars(tm)
    for v in [a, b, c]:
        assert occurs(v, tm) == (v in used)

    # Compare against a separately computed set, with and without
    # missing or spurious variables. Ordering is checked separately.
    for vs in (sorted(used), [a], [b, c], []):
        assert parameters(vs, tm) == (used == set(vs) and accepts(tm, used, set()))

# Fill each half of the 48 KiB workspace independently, then overflow.
ty = a
for _ in range(3071):
    ty = fun(ty, a)
assert run(ty, k)
assert not run(fun(ty, a), k)
tm = k
for _ in range(3072):
    tm = app(k, tm)
assert run(a, tm)
assert not run(a, app(k, tm))
assert occurs(a, tm)
assert not occurs(b, tm)
assert not occurs(a, app(k, tm))  # Too deep, left operand still pending.
assert occurs(a, terms.add(1, 0, ty))
assert not occurs(b, terms.add(1, 0, ty))
print("PASS: RHS scope, hidden parameters, 10000 graphs, 30000 occurrence and 40000 coverage checks")
