"""Cross-check the assembly against direct lookup in a binder environment."""
import ctypes as c
import functools
import mmap
import random

U64, U32 = c.c_uint64, c.c_uint32
LIMIT = (1 << 31) - 1
GUARD = 0xabababab


class Pool(c.Structure):
    _fields_ = [('records', c.POINTER(U64)), ('used', U64), ('cap', U64),
                ('heads', c.c_void_p), ('masks', c.POINTER(U32)),
                ('cache', c.POINTER(U32)), ('filled', U64),
                ('named', c.POINTER(U64)), ('fuel', U64)]


project = c.CDLL('./build/project.so').ht_project
project.argtypes = [c.POINTER(Pool), U64]
project.restype = U64
alpha = c.CDLL('./build/alpha.so').ht_alpha
alpha.argtypes = [c.POINTER(Pool), U64, U64]
alpha.restype = U64


def pack(tag, a, b):
    return tag << 62 | a << 31 | b


def check(nodes, *, cap=65536, fuel=1000000, failure=None, step=True, compare=False):
    n = len(nodes)
    records = (U64 * (2 * cap + 1))()
    masks = (U32 * (cap + 2))()
    cache = (U32 * (n + 2))()
    named = (U64 * (2 * n))()
    for i, key in enumerate(nodes):
        named[2*i] = pack(*key)
    records[-1] = masks[0] = masks[-1] = cache[0] = cache[-1] = GUARD
    with mmap.mmap(-1, 8 << 24) as heads:
        p = Pool(records, 0, cap, c.addressof(U64.from_buffer(heads)),
                 masks, cache, 0, named, fuel)
        assert alpha(p, n, n) == 1 and p.filled == p.used == 0
        if failure is not None:
            result = alpha(p, 1, n) if compare else project(p, n)
            assert result == 0 and p.filled == failure-1
            if p.filled:
                assert project(p, p.filled) == cache[p.filled] != 0
        else:
            if compare:
                # Exercise a growing cache and both argument orders.
                for i in range(2, n+1):
                    left, right = (i-1, i) if i % 2 else (i, i-1)
                    result = alpha(p, left, right)
                    assert p.filled == i
                    assert result == (1 if cache[left] == cache[right] else 2)
            else:
                for i in range(1 if step else n, n+1):
                    assert project(p, i) == cache[i] != 0 and p.filled == i
            counts = (p.fuel, p.used, p.filled)
            for i in reversed(range(1, n+1)):
                assert project(p, i) == cache[i]
            assert counts == (p.fuel, p.used, p.filled)
            # Decode every intermediate node, including ones no named
            # term denotes. Children must precede parents and keys be unique.
            forms, seen = [None], set()
            for i in range(1, p.used+1):
                key = records[2*i-2]
                tag, a, b = key >> 62, key >> 31 & LIMIT, key & LIMIT
                assert key not in seen
                seen.add(key)
                mask = 0
                if tag == 0 and a:
                    assert b == 0 and nodes[a-1][0] == 0
                    mask = 1 << (a % 32)
                if tag >= 2:
                    assert 0 < b < i
                    mask = masks[b]
                    b = forms[b]
                if tag == 2:
                    assert 0 < a < i
                    mask |= masks[a]
                    a = forms[a]
                assert masks[i] == mask
                forms.append((tag, a, b))

            @functools.lru_cache(None)
            def expected(index, env=()):
                tag, a, b = nodes[index-1]
                if tag == 0:
                    if index in env:
                        return (0, 0, env.index(index))
                    return (0, index, 0)
                if tag == 1:
                    return (tag, a, b)
                if tag == 2:
                    return (2, expected(a, env), expected(b, env))
                return (3, nodes[a-1][2], expected(b, (a,)+env))

            for i in range(1, n+1):
                assert forms[cache[i]] == expected(i), (i, nodes[i-1])
                for j in range(1, n+1) if n < 100 else (1, (983*i) % n + 1):
                    assert alpha(p, i, j) == (1 if expected(i) == expected(j) else 2)
            assert counts == (p.fuel, p.used, p.filled)
        assert records[-1] == masks[0] == masks[-1] == cache[0] == cache[-1] == GUARD
        return list(cache)


# Alpha pairs, repeated names under distinct types, shadowing, and a
# signature collision (variables 1 and 33).
atoms = [(0,i,1) for i in range(1,34)] + [(0,1,2), (1,0,1), (1,1,2)]
special = atoms + [(3,1,1), (3,33,33), (3,1,33), (3,1,37), (3,33,37),
                   (2,1,33), (3,1,42), (3,33,43), (3,34,1), (3,1,45)]
ids = check(special)
assert ids == check(special, compare=True)
assert ids[37] == ids[38] != ids[39] and ids[40] == ids[41]
rng = random.Random(43)
nodes = special.copy()
for _ in range(4000):
    i = rng.randint(1, len(nodes))
    if rng.randrange(3):
        nodes.append((2, rng.randint(1, len(nodes)), i))
    else:
        nodes.append((3, rng.randint(1, 34), i))
assert check(nodes, step=False) == check(nodes, compare=True)
check(atoms, cap=len(atoms))
check(atoms, cap=0, failure=1)
check(special, cap=len(atoms)+1, failure=37)
check(special, fuel=0, failure=37)
check(special, fuel=0, failure=37, compare=True)
check(special, cap=len(atoms)+1, failure=37, compare=True)
check(atoms+[(3,1,2)], fuel=0)
for tag in (2, 3):
    for a, b in ((2, 1), (1, 2), (LIMIT, 1), (1, LIMIT)):
        check([(0,1,1), (tag,a,b)], failure=2)
check([(0,1,1)] + [(2,1,i) for i in range(1,1101)] + [(3,1,1101)], failure=1102)
# Shared subtrees must fail safely on fuel exhaustion.
check([(0,1,1)] + [(2,i,i) for i in range(1,60)] + [(3,1,60)], fuel=500, failure=61)
print('PASS: x86 alpha comparison, projection IDs, masks, shadowing, collisions and limits')
