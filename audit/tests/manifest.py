"""The caller's name hints must be fresh before any definition is accepted."""
from ctypes import CDLL, POINTER, addressof, c_uint64, create_string_buffer
from random import Random

check = CDLL("./build/manifest.so").test_manifest
check.argtypes = [c_uint64, c_uint64, POINTER(c_uint64)]
check.restype = c_uint64


def run(names):
    buffers = [create_string_buffer(name) for name in names]
    # Deliberately unusable equation pointers. The prefix reads only names.
    rows = (c_uint64 * (6 * len(names)))()
    for i, (name, buffer) in enumerate(zip(names, buffers)):
        rows[6*i:6*i+6] = [addressof(buffer), len(name), 1, 200, 1, 200]
    ctx = (c_uint64 * 51)()
    ctx[47], ctx[48] = addressof(rows), len(names)
    expected = all(n not in (b"", b"=", b"@") for n in names)
    expected &= len(set(names)) == len(names)
    before = bytes(rows), bytes(ctx)
    assert check(777, 555, ctx) == expected, names
    assert (bytes(rows), bytes(ctx)) == before


run([])
run([b"=", b"="])
run([b"==", b"@@", b"X@", b"=X", b"\0", b"\xff", b"\0\xff"])
for i in range(13):
    values = [b"a"*12 + bytes([j]) for j in range(12)]
    for extra in [b"", b"=", b"@", b"x", *values]:
        run(values[:i] + [extra] + values[i:])
rng = Random(21)
for _ in range(3000):
    values = [rng.randbytes(rng.randrange(1, 33)) for i in range(rng.randrange(1, 45))]
    if rng.randrange(2):
        values.insert(rng.randrange(len(values)+1), rng.choice(values))
    run(values)
run([str(i).encode() for i in range(4096)])
print("PASS: descriptor names, reserved names, nonadjacent duplicates and 3000 random cases")
