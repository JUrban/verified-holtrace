"""Type indices before, between and after the pinned prod and num declarations."""
import ctypes as ct

index = ct.CDLL("build/opindex.so").ht_opindex
index.argtypes = [ct.c_char_p, ct.c_uint64, ct.c_uint64]
index.restype = ct.c_uint64
known = {b"": 0, b"bool": 0, b"fun": 0, b"ind": 0, b"prod": 1, b"num": 2}
for count in (1, 2, 3, 5, 35, 2**31 - 1):
    for base in [*known, b"1", b"recspace", b"prod" * 2048]:
        for name in (base, base[:1], base[:-1], base.upper(), b"\0"+base, base+b"\0", base[::-1]):
            assert index(name, len(name), count) == known.get(name, count+2)
        for i in range(len(base)) if len(base) <= 4 else ():
            for b in range(256):
                s = base[:i]+bytes([b])+base[i+1:]
                assert index(s, len(s), count) == known.get(s, count+2)
print("PASS: reserved type names, pinned indices, one-byte mutations and long names")
