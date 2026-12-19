"""Positive and negative specializations with the same untyped shape."""
from pathlib import Path
import tempfile
import subprocess
import json


def probe(body, expected):
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        before, out = Path(tmp)/"source", Path(tmp)/"result"
        before.write_bytes(b"HOLTrace 1\n"+body)
        result = json.loads(subprocess.check_output(
            ["build/sequents",before,"--poly",out]))["poly"]
        assert result["changed"] == expected, result
        if expected:
            assert b"\nT@" in out.read_bytes()
        else:
            assert before.read_bytes()==out.read_bytes()
        for path in (before, out):
            with path.open("rb") as f:
                subprocess.run(["build/holtrace-20261122/holtrace-verify"],
                               stdin=f, check=True, capture_output=True)


# The same conclusion and assumption specialized at A := bool.
def equation(name):
    return (b"b0bool\naA\nb2 1 0fun\nb2 1 2fun\nc3=\nd1x\ne2 0 1\ne0 2 1\n"
            b"U3\nt3 3\nb2 0 0fun\nb2 0 4fun\nc5=\nd0"+name+
            b"\ne4 4 5\ne0 6 5\nU7\nt7 7\nS!\nt7 7\n")


probe(equation(b"x"), 1)
probe(equation(b"y"), 0)

# In (\z:bool. x:A) y the free occurrence stays free after A := bool.
# With the binder also called x, blindly retaining its name captures x.
def redex(binder):
    head = (b"b0bool\naA\nb2 0 1fun\nb2 1 0fun\nb2 1 3fun\nd0"+binder+
            b"\nd1x\nd0y\nf2 0 1\ne1 3 2\nc4=\ne3 5 4\ne0 6 4\n"
            b"U7\nt7 7\nb2 0 0fun\nb2 0 5fun\n")
    if binder == b"x":
        return head+b"f5 0 0\ne0 8 2\nc6=\ne5 A 9\ne0 B 9\nUC\ntC C\nS!\ntC C\n"
    return head+b"d0x\nf5 0 8\ne0 9 2\nc6=\ne5 B A\ne0 C A\nUD\ntD D\nS!\ntD D\n"


probe(redex(b"z"), 1)
probe(redex(b"x"), 0)
print("PASS: typed specialization, name mismatch and binder capture after type collapse")


def data_case(argument, expected):
    # The source contains (lambda z:A. x) x. Try x := f y and x := f z
    # at both occurrences. In the latter case the first would be captured.
    trace = (b"HOLTrace 1\nb0bool\naA\nb2 1 1fun\nb2 1 0fun\nb2 1 3fun\n"
             b"d1x\nd1y\nd1z\nd2f\nc4=\nf2 2 0\ne1 5 0\ne3 4 6\ne0 7 6\nU8\nt8 8\n"
             b"e1 3 "+argument+b"\nf2 2 9\ne1 A 9\ne3 4 B\ne0 C B\nUD\ntD D\nS!\ntD D\n")
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        before = Path(tmp)/"source"
        before.write_bytes(trace)
        for mode, count in (("data",expected), ("atoms",0)):
            out = Path(tmp)/mode
            record = json.loads(subprocess.check_output(
                ["build/sequents",before,"--"+mode,out]))
            assert record[mode]["changed"] == count, record
            assert record.get("with_compound",0) == count
            if count:
                assert b"\nS@" in out.read_bytes()
            else:
                assert out.read_bytes() == trace
            with out.open("rb") as f:
                subprocess.run(["build/holtrace-20261122/holtrace-verify"],
                               stdin=f, check=True, capture_output=True)


data_case(b"1", 1)
data_case(b"2", 0)
print("PASS: composite substitution and rejection of nested variable capture")
