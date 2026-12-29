"""A consumes exactly two manifest entries in descriptor order."""
import ctypes as ct

word = ct.c_uint64
apins = ct.CDLL("build/apins.so").ht_apins
apins.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, word]
apins.restype = word
for n in (0, 1):
    assert apins(None, None, None, n) == 0


def rows(names, width):
    refs = [ct.create_string_buffer(k) for k in names]
    buf = (word * (len(names) * width))()
    for i, (name, ref) in enumerate(zip(names, refs)):
        buf[i*width:i*width+2] = ct.addressof(ref), len(name)
    return refs, buf


for names in [(b"pack", b"unpack"), (b"ABS_prod", b"REP_prod"),
              (b"a"*4096+b"x", b"a"*4096+b"y"), (b"a\0b", b"a\0c")]:
    rs, desc = rows(names, 2)
    for proposal in (names, names[::-1], (names[0],)*2, (names[1],)*2,
                     (names[0][:-1], names[1]), (names[0], names[1]+b"x"),
                     (names[0], b"x"+names[1][1:])):
        ps, pins = rows(proposal, 6)
        before = bytes(desc), bytes(pins)
        for n in (2, 3, 2**64-1):
            assert apins(None, desc, pins, n) == (names == proposal)
        assert before == (bytes(desc), bytes(pins))
print("PASS: A name order, descriptor bounds, truncation, embedded zero and long names")
