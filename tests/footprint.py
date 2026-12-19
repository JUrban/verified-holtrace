"""Exercise chain exclusivity and graph reachability on a small native trace."""
import json
from pathlib import Path
import subprocess
import tempfile


def counts(trace, tmp, claims, terms, unused=0):
    path = Path(tmp)/"test.50"
    path.write_bytes(trace)
    subprocess.run(["build/holtrace-20261122/holtrace-verify"], input=trace,
                   capture_output=True, check=True)
    stats = json.loads(subprocess.check_output(["build/sequents", path, "--footprint"]))
    for tag, row in stats["private"].items():
        if tag in stats:
            assert row["claims"] == stats[tag]["edges"]
    row = stats["private"]["EFVBsPZSTUR"]
    # Every claim has one cell and all collectible terms are applications.
    assert row == dict(claims=claims, cells=claims, claim_bytes=3*claims,
                       terms=terms, term_bytes=5*terms), row
    assert stats["unused_terms"] == unused
    assert stats["unused_bytes"] == 5*unused


with tempfile.TemporaryDirectory(dir="build") as tmp:
    data = Path("tests/refl.50").read_bytes()
    # TRANS consumes both premises privately. The BETA result is also
    # the final conclusion. Only the two equality applications of REFL go.
    counts(data, tmp, 2, 2)
    counts(data.replace(b"B#\n",b"/!KEEP_REFL\nB#\n"), tmp, 1, 0)
    counts(data.replace(b"V!@\n",b"/!KEEP_BETA\nV!@\n"), tmp, 1, 2)
    # A new command has a direct reference to the old equality.
    counts(data+b"U%\nt%%\n", tmp, 2, 0)
    # An unreferenced duplicate term contributes no savings.
    counts(data+b"e#^&\n", tmp, 2, 2, 1)
print("PASS: private claims, exported premises, explicit inputs and unused terms")
