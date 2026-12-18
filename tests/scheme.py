"""Exercise the actual type scheme matcher on interned type graphs."""
import ctypes as ct
import random

check = ct.CDLL("build/scheme.so").test_scheme
check.argtypes = [ct.POINTER(ct.c_uint64), ct.c_uint64, ct.c_uint64]
check.restype = ct.c_uint64
table = (ct.c_uint64 * (2 * 1000000))()
ids = {}
nodes = [None]


def intern(tag, a, b):
    key = tag << 62 | a << 31 | b
    if key not in ids:
        i = len(nodes)
        table[2 * (i - 1)] = key
        ids[key] = i
        nodes.append((tag, a, b))
    return ids[key]


def var(n):
    return intern(1, n, 0)


def fun(x, y):
    return intern(2, x, y)


def matches(x, y):
    bindings = {}

    def visit(i, j):
        tag, a, b = nodes[i]
        t, c, d = nodes[j]
        if tag == 1:
            return j != ind and bindings.setdefault(i, j) == j
        if tag == 0:
            return i == j
        return t == 2 and visit(a, c) and visit(b, d)
    return visit(x, y)


def test(x, y, expected):
    got = check(table, x, y)
    assert got == expected, (x, y, expected, got)


boolean, ind = intern(0, 0, 0), intern(0, 0, 1)
a, b = var(1), var(2)
same = fun(a, a)
test(same, same, True)
test(boolean, ind, False)
test(ind, a, False)
# The constructor for the surface type ind has the raw leaf as its tag.
individual = fun(ind, fun(boolean, boolean))
test(a, ind, False)
test(a, individual, True)
test(fun(a, fun(boolean, boolean)), individual, False)
test(fun(ind, fun(boolean, a)), individual, True)
test(same, boolean, False)
for bad in (fun(a, boolean), fun(boolean, a), fun(boolean, ind)):
    test(same, bad, False)
test(same, fun(boolean, boolean), True)
test(fun(a, b), fun(b, a), True)
test(fun(a, b), fun(same, fun(a, b)), True)

rng = random.Random(919144)
pool = [boolean, ind] + [var(i) for i in range(1, 25)]
for _ in range(8000):
    x = fun(rng.choice(pool), rng.choice(pool))
    pool.append(x)
    sub = {var(i): rng.choice(pool) for i in range(1, 25)}
    memo = {}

    def instantiate(i):
        if i not in memo:
            tag, l, r = nodes[i]
            memo[i] = fun(instantiate(l), instantiate(r)) if tag == 2 else sub.get(i, i)
        return memo[i]

    y = instantiate(x)
    test(x, y, matches(x, y))
    y = rng.choice(pool)
    test(x, y, matches(x, y))

# Right spines fill the pending stack. Left spines fill the binding array.
x, y = a, boolean
for _ in range(3072):
    x, y = fun(a, x), fun(boolean, y)
test(x, y, True)
test(fun(a, x), fun(boolean, y), False)
x = y = ind
for i in range(1, 3073):
    x, y = fun(x, var(i)), fun(y, boolean)
test(x, y, True)
test(fun(x, var(3073)), fun(y, boolean), False)

# A shared DAG is tiny in memory but visits 2**(h+1)-1 pairs.
x, y = a, boolean
for _ in range(23):
    x, y = fun(x, x), fun(y, y)
test(x, y, True)
test(fun(x, x), fun(y, y), False)
print("PASS: polymorphic schemes, repeated variables, shared types and resource bounds")
