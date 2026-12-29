"""Prune a single exported machine theorem with its independent task.

Retain both laws of *every* subset declaration in the original order, so
the numbers in the independently produced task never depend on pruning.
Also root the t records for every required definition and all three axioms.
"""
import argparse
import hashlib
import json
import mmap
from pathlib import Path
import re
import subprocess
import tempfile


def positions(data, tag):
    i = 0
    while True:
        i = data.find(b"\n"+tag, i)
        if i < 0:
            return
        i += 1
        yield i


def line(data, i):
    end = data.find(b"\n", i)
    if end < 0:
        raise ValueError("truncated line")
    return data[i:end]


def copy(data, i, j, out):
    with memoryview(data)[i:j] as buf:
        if out.write(buf) != len(buf):
            raise OSError("short write")


def root_claims(data, manifest, tagged):
    ops = list(manifest["operators"])[1:]
    subset = list(positions(data, b"A"))
    laws = list(positions(data, b"D"))
    if ([line(data, p).split(b"]")[1].decode() for p in subset] != ops or
            len(laws) != len(ops)):
        raise ValueError("subset order differs from HOL Light")
    constants = {e["symbols"][0][2:] for e in manifest["required"] if len(e["symbols"]) == 1}
    selected = list(positions(data, b"X"))
    if len(selected) != 3:
        raise ValueError("expected three axioms")
    for pos in positions(data, b"C"):
        definition = re.fullmatch(rb"C(?:[!@#$%^&*()]|-?[0-9A-V]+ ?)(.+)", line(data,pos))
        if not definition:
            raise ValueError("malformed definition")
        name = definition[1].decode()
        if name in constants:
            selected.append(pos)
            constants.remove(name)
    if constants:
        raise ValueError(f"missing definitions {sorted(constants)}")

    names = []
    start = 0
    for pos in sorted(selected+subset+laws):
        t = data.find(b"\nt", pos)
        if t < 0 or start > pos:
            raise ValueError(f"missing claim at byte {pos}")
        end = data.find(b"\n", t+1)+1
        if not end:
            raise ValueError("truncated claim")
        copy(data, start, end, tagged)
        name = "SELF_ROOT_" + str(len(names))
        tagged.write(b"/!"+name.encode()+b"\n")
        names.append(name)
        start = end
    copy(data, start, len(data), tagged)
    return names


def prune(source, manifest, goal, dest):
    with tempfile.TemporaryFile(dir=dest.parent) as pruned:
        with tempfile.TemporaryFile(dir=dest.parent) as tagged:
            with source.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as data:
                if not data[:11] == b"HOLTrace 1\n" or len(list(positions(data,b"/"))) != 1:
                    raise ValueError("expected one named result")
                names = root_claims(data, manifest, tagged)
            tagged.seek(0)
            subprocess.run(["build/holtrace-20261122/holtrace-prune", goal, *names],
                           stdin=tagged, stdout=pruned, check=True)
        with mmap.mmap(pruned.fileno(),0,access=mmap.ACCESS_READ) as data:
            labels = list(positions(data,b"/"))
            expected = [b"/!"+s.encode() for s in names+[goal]]
            if [line(data,p) for p in labels] != expected or not data[-len(expected[-1])-1:] == expected[-1]+b"\n":
                raise ValueError("missing temporary root or wrong final theorem")
            tmp = dest.with_suffix(".50.tmp")
            with tmp.open("wb") as out:
                start = 0
                for pos in labels[:-1]:
                    copy(data,start,pos,out)
                    start = data.find(b"\n",pos)+1
                copy(data,start,len(data),out)
            tmp.replace(dest)
    with dest.open("rb") as f:
        print(len(names), "extra roots,", dest.stat().st_size, "bytes,",
              hashlib.file_digest(f, "sha256").hexdigest())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("manifest", type=Path)
    cli.add_argument("goal")
    cli.add_argument("dest", type=Path)
    args = cli.parse_args()
    prune(args.source, json.loads(args.manifest.read_text()), args.goal, args.dest)
