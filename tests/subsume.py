"""Subsumption can erase a hypothesis only if all affected uses allow it."""
import json
from pathlib import Path
import subprocess
import tempfile


def run(tail, expect):
    # Both R and U prove the same equation. Only U needs an assumption.
    # TRANS inherits that assumption twice and merges the copies.
    head = (b"HOLTrace 1\naA\nb0bool\nb2@!fun\nb2#!fun\nc!=\nd$x\n"
            b"e@@!\ne#!@\nR#\nt!\nU!\nt!!\nV!!\nt!!\n")
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        src, dst = Path(tmp)/"input", Path(tmp)/"output"
        src.write_bytes(head+tail)
        stats = json.loads(subprocess.check_output(
            ["build/sequents", src, "--subsume", dst]))["subsume"]
        assert stats["dropped_assumptions"] == expect, stats
        if expect:
            assert b"V@@\nt!\n" in dst.read_bytes()
        else:
            assert src.read_bytes() == dst.read_bytes()
        for path in (src,dst):
            with path.open("rb") as f:
                subprocess.run(["build/holtrace-20261122/holtrace-verify"],
                               stdin=f, capture_output=True, check=True)


run(b"R#\nt!\n", 1)
run(b"/!PUBLIC\nR#\nt!\n", 0)
run(b"S!\nt!!\nR#\nt!\n", 0)
run(b"T!\nt!!\nR#\nt!\n", 0)
run(b"", 0)
# DEDUCT_ANTISYM_RULE discharges both copies, so the final empty set
# stays unchanged when the two incoming proofs lose the hypothesis.
run(b"Z!!\nb2##fun\nb2$!fun\nc!=\ne@!@\ne%!#\nt!\n", 1)
print("PASS: assumption removal, exports, S, T, EOF and deduction")
