"""Call the linked freshness checks with the descriptor layout left by A."""
import ctypes as ct

word = ct.c_uint64
names = ct.CDLL("build/anames.so").test_anames
names.argtypes = [ct.c_void_p, ct.c_void_p, ct.POINTER(word)]
names.restype = word


def table(width, fields):
    rows = (word * (width*len(fields)))()
    refs = [ct.create_string_buffer(k) for k in fields]
    for i, (k, ref) in enumerate(zip(fields, refs)):
        rows[i*width:i*width+2] = ct.addressof(ref), len(k)
    rows.refs = refs
    return rows


def check(descriptor, live, proposal, result):
    ctx = (word*60)()
    buf = table(2, descriptor)
    ops = table(4, live)
    pins = table(6, proposal)
    ctx[47:49] = ct.addressof(pins), len(proposal)
    ctx[57:59] = ct.addressof(ops), len(live)
    param = word(0x56789abc)
    before = [bytes(x) for x in (buf, ops, pins, ctx)]
    assert names(ctx, buf, ct.byref(param)) == result
    assert not result or param.value == 0x56789abc
    assert before == [bytes(x) for x in (buf, ops, pins, ctx)]


live = [b"ind"]
for op, a, r, k in [(b"1", b"one_ABS", b"one_REP", 3),
                    (b"prod", b"ABS_prod", b"REP_prod", 1),
                    (b"num", b"mk_num", b"dest_num", 2),
                    (b"recspace", b"_mk_rec", b"_dest_rec", 6),
                    (b"num\0", b"pa", b"pr", 7)]:
    desc = [op, a, r, b"A", b"B"]
    check(desc, live, [a, r, b"later"], k)
    for proposal in ([], [a], [r, a], [a, a], [a[:-1], r], [a, r+b"!"]):
        check(desc, live, proposal, 0)
    live.insert(0, op)
    check(desc, live, [a, r], 0)
for op in (b"bool", b"fun", b"ind", b""):
    check([op, b"pack", b"unpack"], live, [b"pack", b"unpack"], 0)
print("PASS: A name checks, live operators, primitive rejection and parameter ID preservation")
