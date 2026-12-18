"""Call the A witness check after resolving both backward references."""
import ctypes as ct
import random

u64 = ct.c_uint64
witness = ct.CDLL("build/witness.so").ht_witness
witness.argtypes = [ct.POINTER(u64), u64, u64]
witness.restype = u64
ctx = (u64 * 27)()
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
