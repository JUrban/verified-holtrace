"""Exercise repeated typed wildcards in the untrusted substitution pass."""
import json
from pathlib import Path
import subprocess
import tempfile


def ordinary(after, expected):
    # Terms 1,2 are x,y at bool. 4 is x=x, 6 is y=y and 7 is y=x.
    # An assumption of x=x only instantiates to the first of those two.
    src = (b"HOLTrace 1\nb0bool\nb2!!fun\nb2@!fun\nc!=\nd#x\nd#y\n"
           b"e@0 1\ne#3 1\ne@0 2\ne#5 2\ne#5 1\nU4\nt4 4\n" + after)
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        before, out = Path(tmp)/"before", Path(tmp)/"after"
        before.write_bytes(src)
        for method in ("atoms","instances"):
            out.unlink(missing_ok=True)
            result = json.loads(subprocess.check_output(
                ["build/sequents",before,"--"+method,out]))[method]
            assert result["changed"] == expected, result
            if expected:
                assert b"S@&^\n" in out.read_bytes()
            else:
                assert out.read_bytes() == src
            with out.open("rb") as f:
                subprocess.run(["build/holtrace-20261122/holtrace-verify"],
                               stdin=f, check=True, capture_output=True)
        with before.open("rb") as f:
            subprocess.run(["build/holtrace-20261122/holtrace-verify"],
                           stdin=f, check=True, capture_output=True)


ordinary(b"U6\nt6 6\nS!\nt6 6\n", 1)
ordinary(b"U7\nt7 7\nS!\nt7 7\n", 0)
ordinary(b"U6\nt6 6\n/!SAVED\nS!\nt6 6\n", 0)
ordinary(b"U4\nt4 4\nS!\nt4 4\n", 0)
print("PASS: simultaneous substitution, conflicting occurrence, shared parent, identity")


def under_binder(literal, expected):
    # The free x of (literal x) can change to y only if literal does
    # not depend on x. In particular, its own bound x may stay intact.
    data = (b"HOLTrace 1\nb0bool\nb2!!fun\nd@x\nd@y\n" + literal +
            b"e@2 0\ne@2 1\nU3\nt3 3\nU4\nt4 4\nS!\nt4 4\n")
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        before, out = Path(tmp)/"before", Path(tmp)/"after"
        before.write_bytes(data)
        result = json.loads(subprocess.check_output(
            ["build/sequents",before,"--closed",out]))
        assert result["instances"]["changed"] == expected, result
        assert result["closed_terms"] == expected
        if expected:
            assert b"S@%$\n" in out.read_bytes()
        else:
            assert out.read_bytes() == data
        for path in (before, out):
            with path.open("rb") as f:
                subprocess.run(["build/holtrace-20261122/holtrace-verify"],
                               stdin=f, check=True, capture_output=True)


under_binder(b"f!0 0\n", 1)
under_binder(b"f!1 0\n", 0)
print("PASS: fixed closed lambda and open lambda with a free source variable")


def open_lambda(body, arg, expected):
    # The first sequent assumes (lambda z. x) x. Both x occurrences
    # must change consistently and the binder must stay fixed.
    src = (b"HOLTrace 1\nb0bool\nb2!!fun\nd@x\nd@y\nd@z\n"
           b"f!2 0\ne@3 0\nU4\nt4 4\nf!2 " + body +
           b"\ne@5 " + arg + b"\nU6\nt6 6\nS!\nt6 6\n")
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        before, out = Path(tmp)/"source", Path(tmp)/"result"
        before.write_bytes(src)
        result = json.loads(subprocess.check_output(
            ["build/sequents",before,"--lambda",out]))
        assert result["instances"]["changed"] == result["open_matches"] == expected, result
        alternative = Path(tmp)/"atomic"
        variant = json.loads(subprocess.check_output(
            ["build/sequents",before,"--atoms",alternative]))
        assert variant["atoms"]["changed"] == variant["atoms"]["under_binders"] == expected, variant
        assert alternative.read_bytes() == out.read_bytes()
        if expected:
            assert b"S@&^\n" in out.read_bytes()
        else:
            assert out.read_bytes() == src
        for path in (before, out):
            with path.open("rb") as f:
                subprocess.run(["build/holtrace-20261122/holtrace-verify"],
                               stdin=f, check=True, capture_output=True)


open_lambda(b"1", b"1", 1)
open_lambda(b"2", b"2", 0)
open_lambda(b"1", b"0", 0)
print("PASS: substitution under a binder, capture and conflicting external occurrence")
