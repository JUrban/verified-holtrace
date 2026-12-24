#!/usr/bin/env python3
"""The proof file and the request copies stay independent of publication."""
from pathlib import Path
import sys
import struct
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
exe = root/"build"/("holtrace-goals" if "--goals" in sys.argv else "holtrace-goals-intro")
header = b"HOLTrace 1\n"


def read(name):
    return (root/"tests"/(name+".50")).read_bytes()


def run(label, gs, bs, count=None, hints=None, reason=b""):
    with tempfile.TemporaryDirectory() as d:
        g, b, h = [Path(d)/name for name in ("goals", "proof", "hints")]
        g.write_bytes(gs)
        b.write_bytes(bs)
        if hints is not None:
            h.write_bytes(hints)
        args = [exe, "--stream", "--diagnose", "--save-hints" if hints is None else "--hints", h, g, b]
        p = subprocess.run(args, capture_output=True, timeout=30)
        expected = (100, b"") if count is None else (0, f"accepted {count} requests\n".encode())
        if (p.returncode, p.stdout) != expected or reason not in p.stderr:
            raise AssertionError((label, p))
        print(label, "rejected" if count is None else count)
        return h.read_bytes() if h.exists() else None


def replace_tail(hints, before, after):
    size, = struct.unpack_from("<Q", hints, 16)
    assert hints[-size:].count(before) == 1
    tail = hints[-size:].replace(before, after)
    return hints[:16]+struct.pack("<Q", len(tail))+hints[24:-size]+tail


def rename(trace, name):
    for prefix in [b"d#", b"C!", b"c%"]:
        trace = trace.replace(prefix+b"T\n", prefix+name+b"\n")
    return trace


stage1 = b"before either VM limit"
stage2 = b"proof or appendix rejected"
empty = run("no declarations", header, header, 0)
omit = read("omitted")
used = run("unused standard symbols absent", header, omit, 0)
run("C without t", omit+b"X!\nt!\n", omit, 1)
run("extra unrelated symbol", header, rename(omit, b"foo"), 0, empty)
for name in [b"T", b"F", b"ONE_ONE", b"ONTO"]:
    run("missing required "+name.decode(), header, rename(omit, name), hints=empty, reason=stage1)
run("changed axiom meaning", header, rename(omit, b"ONTO"))
run("renamed standard binder", header, omit.replace(b"d%p", b"d%q"), 0)
run("stock MONO_EXISTS", read("mono-goals"), read("mono-proof"), 1)

# Both bodies are legitimate definitions. The only difference is in
# which binder owns the variable. Neither C is followed by a theorem.
foo = (b"b0bool\nb2!!fun\nb2@!fun\nb2!#fun\nb2@!fun\nc!=\nd#foo\ne@@!\n"
       b"d%p\nd%q\nf$!@\nf##!\ne%%!\nC!foo\n")
first = header+foo
second = first.replace(b"d%q", b"d%p")
one = run("unpublished first projection", first, first, 0)
two = run("unpublished second projection", second, second, 0)
run("bound name in unpublished C", first, first.replace(b"d%p", b"d%r"), 0)
run("changed C after valid comparison", first, second, hints=one, reason=stage2)
run("changed specification", first, second, hints=two, reason=stage1)
run("missing C", first, header, hints=one, reason=stage2)
run("an inference still needs its t", header, omit+b"R!\n", hints=used, reason=stage2)

pack = read("pack-goals")
proof = read("pack-pruned")
assert b"\nD" not in proof
h = run("stock subset without either law", pack, proof, 1)
run("saved subset", pack, proof, 1, h)
run("unpublished D", pack, proof+b"D0\n", 1, h)
run("unknown companion", pack, proof, hints=replace_tail(h, b"\nD0\n", b"\nD1\n"), reason=stage2)
run("copy after companion", pack, proof, hints=replace_tail(h, b"\nD0\n", b"\nD0\nS0\nt!\n"), reason=stage1)
run("wrong witness", pack, proof.replace(b"A#@!]", b"A#@#]"), hints=h)
run("changed representation", pack, proof.replace(b"]unpack]", b"]unwrap]"), hints=h, reason=stage2)

goals, trace = read("requests-coin-goals"), read("requests-coin-proof")
assert b"\nD" not in trace
h = run("stock coin, reverse order", goals, trace, 2)
run("stock coin from saved hints", goals, trace, 2, h)
run("late false claim", goals, trace+b"R!\nt!\n", hints=h)
