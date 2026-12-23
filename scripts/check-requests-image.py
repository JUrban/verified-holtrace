#!/usr/bin/env python3
"""Compare the program in the executable to the two inputs of the HOL proof."""

from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
exe = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "build" / "requests"


def output(*args):
    return subprocess.check_output(args, text=True).splitlines()


def section(path, name):
    row, = [line.split() for line in output("objdump", "-h", path)
            if len(line.split()) >= 7 and line.split()[1] == name]
    size, vma, offset = (int(row[i], 16) for i in [2, 3, 5])
    return vma, path.read_bytes()[offset:offset+size]


def check(name, sec, expected):
    addr, length, kind, symbol = next(
        line.split() for line in output("nm", "-S", "--defined-only", exe)
        if line.split()[-1] == name)
    base, data = section(exe, sec)
    start, size = int(addr, 16)-base, int(length, 16)
    if start < 0 or size != len(expected) or data[start:start+size] != expected:
        raise SystemExit(f"{name} in {exe} differs from proof input")
    print(f"{name}  {size} bytes  sha256 {sha256(expected).hexdigest()}")


code = section(root / "build" / "requests.o", ".text")[1]
literal = (root / "proof" / "rq_x86.ml").read_text().split("let RQ_RUNTIME_EXEC")[0]
if code != bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal)):
    raise SystemExit("requests.o differs from the HOL byte literal")
table = bytearray()
for line in (root / "src" / "requests.inc").read_text().splitlines():
    match = re.fullmatch(r"RQ\((\d+),(\d+),(\d+)\)", line)
    if not match:
        raise SystemExit(f"bad program row {line!r}")
    table += struct.pack("<HHHH", *map(int, match.groups()), 0)
check("rq_check", ".text", code)
check("program", ".rodata", table)
