"""Test the equality decoder and LHS name/type extraction on generated graphs."""
import ctypes as ct
from random import Random

word = ct.c_uint64
ptr = ct.POINTER(word)
check = ct.CDLL("build/defhead.so").test_defhead
check.argtypes = [ptr, ct.c_char_p, ptr, word, word, word, ptr]
check.restype = word


def run(name, tag, ty):
    # Suffix 1 is the last byte. The full name starts with a namespace.
    names = (word * (2 * (len(name) + 1)))()
    for i, c in enumerate(reversed(bytes([tag]) + name)):
        names[2*i] = (i << 8) | c
    eq = (1 << 62) | ty
    lhs = ((len(name) + 1) << 31) | ty
    partial = (2 << 62) | (1 << 31) | 2
    root = (2 << 62) | (3 << 31) | 4
    terms = (word * 10)(eq, 0, lhs, 0, partial, 0, ty, 0, root, 0)

    def verify(expected, namespace=tag, accept=False):
        result = (word * 3)()
        status = check(names, expected, terms, len(expected), (5 << 32) | 1, namespace, result)
        assert status == int(accept)
        if accept:
            assert list(result) == [4, ty, len(name)]

    verify(name, accept=True)
    verify(name, ord("c") if tag == ord("v") else ord("v"))
    verify(name + b"x")
    verify(name[:-1])
    verify(bytes([name[0] ^ 128]) + name[1:])
    for off, key in [(0, eq | (1 << 31)), (2, eq), (4, lhs), (8, partial | (1 << 62))]:
        saved, terms[off] = terms[off], key
        verify(name)
        terms[off] = saved


rng = Random(53)
for tag in b"vc":
    for name in [b"T", b"_FALSITY_", b"?!", bytes(range(256)), b"a" * 8192]:
        run(name, tag, 1)
    for _ in range(1500):
        run(rng.randbytes(rng.randint(1, 50)), tag, rng.randint(1, (1 << 31) - 1))
print("PASS: definition equation tags, namespaces, exact byte names, type and RHS IDs")
