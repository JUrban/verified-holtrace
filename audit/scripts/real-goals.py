#!/usr/bin/env python3
"""Make a short, reviewable real-arithmetic specification from a reference export.

This is an untrusted transformation of the two pinned files. The theorem
starts with the resulting bytes. Keep the type numbering by retaining
all introductions through real. Turn their nonemptiness witnesses into
requests too, so no proof of nonemptiness needs to be in the goals file.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
GOALS = (b"REAL_ADD_SYM", b"REAL_ADD_LID", b"REAL_MUL_SYM", b"REAL_ABS_POS")
TYPES = (b"1", b"prod", b"num", b"recspace", b"sum", b"option", b"list", b"char",
         b"nadd", b"hreal", b"real")
EXPORTS = {
    "hol_lib": ("96c2a80e050b34d34357cb69d5010d521e0c1f8f58067c73ea46082cd733e93e", TYPES),
    "prime": ("dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631",
              (b"prod", b"num", b"nadd", b"hreal", b"real")),
}


def goals(export):
    digest, types = EXPORTS[export]
    source = (ROOT / "build" / (export + ".50")).read_bytes()
    if hashlib.sha256(source).hexdigest() != digest:
        raise ValueError(f"expected the {export}.50 file from make reference")

    # In these exports every selected claim is a P immediately followed
    # by a hypothesis-free t. Since no new object or theorem is inserted,
    # the t operand can serve unchanged as the preceding X operand.
    rows = []
    operators = []
    labels = []
    requests = []
    keep = None
    last = -1
    for line in source.splitlines(keepends=True):
        rows.append(line)
        if line.startswith(b"t"):
            last = len(rows)-1
            if keep is not None:
                rows.append(b"/!" + keep + b"\n")
                labels.append(keep)
                keep = None
        if line.startswith(b"A"):
            if b"!]" not in line or keep is not None:
                raise ValueError("expected A to cite the most recent theorem")
            name = line.split(b"]")[1]
            operators.append(name)
            keep = b"TYPE_" + name
            rows.insert(last+1, b"/!WITNESS_" + name + b"\n")
        elif line.startswith(b"/!") and line[2:-1] in GOALS:
            requests.append(line[2:-1])
        else:
            continue
        if (last < 1 or not rows[last-1].startswith(b"P") or
                not re.fullmatch(rb"t([!@#$%^&*()]|-?[0-9A-V]+)\n", rows[last])):
            raise ValueError("expected a P and a single hypothesis-free conclusion")
        rows[last-1] = b"X" + rows[last][1:]
        if len(requests) == len(GOALS):
            break

    if tuple(requests) != GOALS or tuple(operators) != types or len(labels) != len(types):
        raise ValueError("unexpected declarations or theorem labels")
    pruner = ROOT / "build/holtrace-20261122/holtrace-prune"
    data = subprocess.check_output([pruner, *labels, *requests], input=b"".join(rows))
    if data.count(b"\nX") != len(types)+len(GOALS) or data.count(b"\nA") != len(types):
        raise ValueError("pruning changed the request or declaration count")
    return data


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("export", choices=EXPORTS, nargs="?", default="hol_lib")
    sys.stdout.buffer.write(goals(cli.parse_args().export))
