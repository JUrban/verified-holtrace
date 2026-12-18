"""Differential replay of type declarations only. No theorem checking here.

The input contains a, b and A rows in file order. Python supplies the
declaration context, a / bool / fun slot publication and control flow.
Only the local routines and the combined resolver run as assembly. On each row, check
operand positions independently and compare ID equality in both directions
with a dictionary keyed by flat, named surface syntax and earlier IDs.
"""
import collections
import ctypes as ct
import hashlib
import json
import re
import sys

word = ct.c_uint64
ptr = ct.POINTER(word)


def routine(lib, function, args):
    f = getattr(lib, function)
    f.argtypes = args
    f.restype = word
    return f


class Magnitude(ct.Structure):
    _fields_ = [("count", word), ("left", word)]


count_args = routine(ct.CDLL("build/tyarity.so"), "ht_tyarity",
                     [ct.c_void_p, word, ct.c_void_p, word])
count_args.restype = Magnitude
build = ct.CDLL("build/tybuild.so")
read = ct.CDLL("build/typaram.so")
ops = ct.CDLL("build/tylookup.so")
extend = routine(ct.CDLL("build/tyextend.so"), "test_tyextend",
                  [ct.c_void_p, word, ptr, ptr, word])
intern = routine(build, "test_tybuild", [ptr, word])
chain = routine(build, "test_tychain", [ptr, ptr, word])
params = routine(read, "test_typaram", [ct.c_void_p, word, ptr, ct.c_void_p, word, ptr])
lookup = routine(ops, "ht_tylookup", [ct.c_void_p, word, ct.c_void_p, word, word])

# The capacity mask is constant for the entire replay.
cap = (1 << 22) - 1
records = (word * (2 * cap))()
heads = (word * (1 << 24))()
slots = (word * cap)()
ctx = (word * 60)()
classes = (ct.c_ubyte * 512).in_dll(read, "ht_class_data")
ctx[4:8] = ct.addressof(records), 0, cap, ct.addressof(heads)
ctx[12:15] = ct.addressof(slots), 0, cap
ctx[18] = ct.addressof(classes)
rows = (word * (4 * 512))()
operators = {}
bool_id = intern(ctx, 0)
marker = intern(ctx, 1)
scratch = (word * 1024)()
workspace = (word * 1024)()
dest = ct.addressof(scratch) + 16
out = (word * 2)()
shorts = b"!@#$%^&*()"
mag = re.compile(rb"[0-9A-V]+ ?")
surface = {}
codes = set()
named_vars = {}
stats = collections.Counter()
digest = hashlib.sha256()
uses = collections.Counter()


def number(line, pos):
    m = mag.match(line, pos)
    assert m, (line, pos)
    digits = m[0].rstrip()
    assert len(digits) == 1 or digits[0] != 48
    return int(digits, 32), m.end()


def add(name, arity, index):
    count = len(operators)
    assert name and name not in operators and name not in (b"bool", b"fun")
    assert count < 512
    a = (word * index)(*([bool_id] * index))
    stamp = chain(ctx, a, index)
    assert stamp
    buf = ct.create_string_buffer(name)
    operators[name] = arity, stamp, buf
    i = len(rows) - 4 * (count + 1)
    rows[i:i+4] = ct.addressof(buf), len(name), arity, stamp
    ctx[57:60] = ct.addressof(rows) + i * 8, count + 1, marker


def apply(line):
    n, pos = number(line, 1)
    assert n <= len(scratch) - 2
    buf = ct.create_string_buffer(line)
    result = count_args(ct.addressof(buf) + 1, len(line) - 1,
                        ct.addressof(classes), len(scratch) - 2)
    assert result.count == n and result.left == len(line) - pos
    count = ctx[13]
    assert params(ct.addressof(buf) + pos, len(line) - pos, ctx, dest, n, out) == 1
    # Compare independently decoded physical positions and the suffix.
    for i in range(n):
        d = shorts.find(line[pos:pos+1])
        if d >= 0:
            idx, pos = count - 1 - d, pos + 1
        elif line[pos] == 45:
            distance, pos = number(line, pos + 1)
            idx = count - distance
        else:
            idx, pos = number(line, pos)
        assert 0 <= idx < count and scratch[2 + i] == slots[idx]
    assert out[0] == ct.addressof(buf) + pos and out[1] == len(line) - pos
    name = line[pos:]
    key = (b"b", name, *scratch[2:2+n])
    if name == b"bool":
        assert n == 0
        return key, bool_id
    if name == b"fun":
        assert n == 2
        return key, intern(ctx, 2 << 62 | scratch[2] << 31 | scratch[3])
    start = ct.addressof(rows) + ct.sizeof(rows) - 32 * len(operators)
    stamp = lookup(out[0], out[1], start, len(operators), n)
    assert stamp and (n, stamp) == operators[name][:2]
    uses[name.decode("ascii")] += 1
    scratch[0], scratch[1] = marker, stamp
    # Run the combined routine first, so that lookup and insertion both run.
    got = extend(ct.addressof(buf) + 1, len(line) - 1, ctx, workspace, len(workspace) - 2)
    assert got and got == chain(ctx, scratch, n + 2)
    assert workspace[:n+2] == scratch[:n+2] and ctx[13] == count + 1 and slots[count] == got
    return key, got


add(b"ind", 0, 0)
for raw in sys.stdin.buffer:
    digest.update(raw)
    assert raw.endswith(b"\n")
    line = raw[:-1]
    opcode = line[:1]
    stats[opcode.decode("ascii")] += 1
    if opcode == b"A":
        _, name, _, _, *vs, end = line.split(b"]")
        assert not end
        index = {b"prod": 1, b"num": 2}.get(name, 2 + len(operators))
        add(name, len(vs), index)
        continue
    if opcode == b"a":
        key = (b"a", line[1:])
        symbol = named_vars.setdefault(key, len(named_vars) + 1)
        got = intern(ctx, 1 << 62 | symbol << 31)
    else:
        assert opcode == b"b"
        key, got = apply(line)
    assert got and got <= ctx[5]
    if key in surface:
        assert surface[key] == got
    else:
        assert got not in codes
        surface[key] = got
        codes.add(got)
    if opcode == b"a" or key[1] in (b"bool", b"fun"):
        slots[ctx[13]] = got
        ctx[13] += 1

assert ctx[13] > 0
print(json.dumps(dict(type_rows_sha256=digest.hexdigest(), records=stats,
                      wire_slots=ctx[13], distinct_surface=len(codes),
                      dictionary_nodes=ctx[5], applications=uses), sort_keys=True, indent=2))
