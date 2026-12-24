"""Run both checkers on the native writer and local shortening passes."""
from pathlib import Path
import tempfile
import subprocess
import sys
sys.path.insert(0,"benchmark")
from shortening import check_native

with tempfile.TemporaryDirectory(dir="build") as directory:
    work = Path(directory)
    source = Path("build/prime.50")
    def write(src,out,*opts):
        with out.open("wb") as stream:
            subprocess.run(["build/repack",src,*opts], stdout=stream, check=True)
    for name, opts in [
        ("raw", []),
        ("palette", ["--palette"]),
        ("sparse", ["--sparse"]),
        ("lift", ["--lift","--partition"]),
        ("cuts", ["--cuts"]),
        ("matched", ["--cuts","--match"]),
        ("placed", ["--cuts","--match","--partition"]),
        ("shared", ["--cuts","--schemes","--partition"]),
        ("combined", ["--cuts","--match","--schemes","--partition"]),
    ]:
        out = work/name
        write(source,out,*opts)
        results = check_native(out,"prime")
        if name=="raw":
            assert results["claims"]==91068
        elif name in ("palette","sparse"):
            assert results["claims"]==91068 and results["terms"]>176338
            write(source,work/"palette-again",*opts)
            assert out.read_bytes()==(work/"palette-again").read_bytes()
        elif name=="lift":
            assert results["claims"]==84608 and b"htLift0" in out.read_bytes()
            again = work/"lift-again"
            write(out,again,*opts)
            assert check_native(again,"prime")["claims"]==83969
            assert b"htLiftX0" in again.read_bytes()
            write(again,work/"merged","--merge","--cuts","--partition")
            assert check_native(work/"merged","prime")["claims"]==81842
        elif name=="cuts":
            assert results["claims"]<90000
        elif name=="matched":
            matched = results
            assert results["claims"]<81000
        elif name=="shared":
            assert results["claims"]==83199
            assert b"htSymX" in out.read_bytes()
        elif name=="combined":
            assert results["claims"]<matched["claims"]
        elif name=="placed":
            assert results["claims"]==matched["claims"] and results["terms"]>matched["terms"]
            write(source,work/"repeat",*opts)
            assert out.read_bytes()==(work/"repeat").read_bytes()
    # The RHS of the introduced substitution could be captured under the
    # binder. Leave that claim alone. In the control the same match is safe.
    for arg,accepted in [(b"1",True),(b"2",False)]:
        trace = (b"HOLTrace 1\nb0bool\naA\nb2 1 1fun\nb2 1 0fun\nb2 1 3fun\n"
                 b"d1x\nd1y\nd1z\nd2f\nc4=\nf2 2 0\ne1 5 0\ne3 4 6\ne0 7 6\nU8\nt8 8\n"
                 b"e1 3 "+arg+b"\nf2 2 9\ne1 A 9\ne3 4 B\ne0 C B\nUD\ntD D\nS!\ntD D\n"
                 b"b2 0 0fun\nb2 0 5fun\nc6=\ne5 E 8\ne0 F D\nZ0!\nt8 D G\n/!end\n")
        inp=work/"input"
        inp.write_bytes(trace)
        out=work/"result"
        write(inp,out,"--match")
        # The final deduction keeps both sequents live during matching.
        with out.open("rb") as stream:
            subprocess.run(["build/holtrace-20261122/holtrace-verify"],stdin=stream,check=True)
        assert any(line.startswith(b"S") and len(line)>2 for line in out.read_bytes().splitlines())==accepted
print("PASS: pruning, instantiation, binder capture, layout and deterministic native output")
