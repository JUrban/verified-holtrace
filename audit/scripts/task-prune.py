#!/usr/bin/env python3
"""Ask the stock pruner to preserve declaration and axiom claims through a target.

The pruner may otherwise retain an introduction but drop its equation.
Temporary labels change neither inference numbers nor term references. As in
machine_prune.py, remove them after pruning. Always check the resulting file
against a separately reviewed task.
"""
import argparse
import mmap
from pathlib import Path
import re
import subprocess
import tempfile

from machine_prune import copy, line, positions


PREFIX = b"HT_TASK_KEEP_"
SHORT = b"!@#$%^&*()"


def roots(data, name):
    """Resolve the requested / label, even when it follows later claims."""
    count = 0
    target = None
    retain = []
    pending = False
    if data.readline() != b"HOLTrace 1\n":
        raise ValueError("expected HOLTrace 1")
    for record in iter(data.readline, b""):
        tag = record[0]
        if 65 <= tag <= 90:
            pending = tag in b"CADX"
        elif tag == ord("t"):
            if pending:
                retain.append(count)
            count += 1
            pending = False
        elif tag == ord("/"):
            match = re.fullmatch(rb"/([!@#$%^&*()]|-?[0-9A-V]+ ?)(.+)\n", record)
            if not match or match[2].startswith(PREFIX):
                raise ValueError("invalid or reserved theorem label")
            if match[2] != name:
                continue
            if target is not None:
                raise ValueError("ambiguous theorem label")
            ref = match[1]
            if ref in SHORT:
                target = count-1-SHORT.index(ref)
            else:
                target = int(ref, 32) + (count if ref.startswith(b"-") else 0)
            if not 0 <= target < count:
                raise ValueError("theorem label out of range")
    if target is None:
        raise ValueError("missing theorem label")
    return [i for i in retain if i < target]


def base32(n):
    digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUV"
    out = b""
    while True:
        n, digit = divmod(n, 32)
        out = digits[digit:digit+1]+out
        if not n:
            return out


def prune(source, name, dest):
    with tempfile.TemporaryFile(dir=dest.parent) as pruned:
        with tempfile.TemporaryFile(dir=dest.parent) as tagged:
            with source.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
                indices = roots(data, name)
                copy(data, 0, len(data), tagged)
            labels = [PREFIX+str(i).encode() for i in indices]
            for i, label in zip(indices, labels):
                tagged.write(b"/"+base32(i)+b" "+label+b"\n")
            tagged.seek(0)
            subprocess.run(["build/holtrace-20261122/holtrace-prune", name, *labels],
                           stdin=tagged, stdout=pruned, check=True)
        with mmap.mmap(pruned.fileno(), 0, access=mmap.ACCESS_READ) as data:
            # holtrace-prune moves labels immediately after their t.
            last = data.rfind(b"\nt")
            found = []
            skip = []
            target_last = False
            for pos in positions(data, b"/"):
                label = line(data, pos)
                if label.startswith(b"/!"+PREFIX):
                    found.append(label[2:])
                    skip.append((pos, pos+len(label)+1))
                if label == b"/!"+name and pos > last >= 0:
                    target_last = True
            if not target_last or found != labels:
                raise ValueError("missing retained claim or wrong final theorem")
            with dest.open("xb") as out:
                start = 0
                for pos, end in skip:
                    copy(data, start, pos, out)
                    start = end
                copy(data, start, len(data), out)
    print(f"Retained {len(indices)} extra roots. Review the task and check the proof.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("theorem")
    cli.add_argument("-o", type=Path, required=True)
    args = cli.parse_args()
    prune(args.source, args.theorem.encode("ascii"), args.o)
