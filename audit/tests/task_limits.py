"""Exercise file-checker limits with tiny, highly shared HOLTrace inputs."""
from pathlib import Path
import subprocess
import tempfile

HEADER = "HOLTrace 1\n"
BOOL = HEADER + "b0bool\nb2!!fun\nb2@!fun\n"
VERIFY = Path("build/holtrace-20261122/holtrace-verify")


def binder(depth):
    # The leaf x and each g application on its path need a frame to
    # close the binder. The final claim proves (\x. g ... x) = itself.
    return (BOOL + "d0x\nd1g\ne0 1 0\n" + "e0 1!\n"*(depth-2)
            + "f1 0!\nR!\nb2 1 0fun\nb2 1!fun\nc!=\ne3!@\ne0!#\nt!\n")


def repeated(n, rule):
    # Replace x with x=x, using the same node twice each time.
    more = "e1 1!\ne0!@\n"*(n-1)
    s = BOOL + "d0x\nc2=\ne1 1 0\ne0!0\n" + more
    if rule == "T":
        return s + "R#\nt!\nT!\nt!\n"
    if rule == "S":
        return s + "R#\nt!\nS!0 0\nt!\n"
    if rule == "F":
        return s + "U!\nt!!\nd0z\nF!!\nb2 1 0fun\nb2 1!fun\nc!=\nf1@%\ne3@!\ne0!@\nt^!\n"
    assert rule == "C"
    # Start with a closed T in place of x for a constant definition.
    t = Path("tests/truth.50").read_text().split("R&\n")[0]
    return (t + "e1 0 9\ne0!9\n" + "e1 0!\ne0!@\n"*(n-1)
            + "d0deep\ne1 0!\ne0!#\nC!deep\nc0deep\ne1 0!\ne0!^\nt!\n")


def run(directory):
    goals = directory/"empty.50"
    goals.write_text(HEADER)
    proof = directory/"proof.50"

    def check(binary, text, *errors):
        proof.write_text(text)
        result = subprocess.run(["build/"+binary, "--expect", "0", goals, proof],
                                capture_output=True, text=True, timeout=60)
        assert result.returncode == (100 if errors else 0), (binary, result)
        assert all(e in result.stderr for e in errors), result
        if errors:
            assert not result.stdout, result
        if "inspect inference" in result.stderr:
            assert "exceeds" not in result.stderr

    def reference(text):
        if VERIFY.exists():
            subprocess.run([VERIFY], input=text, text=True, capture_output=True,
                           timeout=90, check=True)

    for name, capacity in [("check", 1024), ("check-deep", 8192), ("check-long", 8192)]:
        check(name, binder(capacity))
        hint = [] if name == "check-long" else ["build/check-large"]
        check(name, binder(capacity+1), f"needs {capacity+1} frames (stack limit {capacity})", *hint)
        check(name, repeated(4, "T")[:-3]+"t0\n", "inspect inference/claim 2")
    check("check-deep", binder(1025))
    for n, rule, peak, visits, limit in [
            (24, "T", 24, 100663292, 67108864),
            (23, "S", 23, 33554429, 16777216),
            (23, "F", 23, 33554429, 16777216),
            (22, "C", 22, 25165821, 16777216)]:
        proof_text = repeated(n, rule)
        reference(proof_text)
        check("check", repeated(n-1, rule))
        for name in ("check", "check-deep", "check-long"):
            if name == "check-long" and rule != "C":
                check(name, proof_text)
            else:
                check(name, proof_text, f"at claim 2, {rule}", "exceeds visit limit",
                      f"needs {peak} pending entries", f"{visits} visits, limit {limit}")
    print("PASS: file checker stack boundaries, T/S/F and C visits, wrong conclusion")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp))
