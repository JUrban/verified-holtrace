#!/usr/bin/env python3
"""Compare the program in the executable to the two inputs of the HOL proof."""

from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
legacy = sys.argv[1:2] == ["--legacy"]
intro = sys.argv[1:2] in (["--intro"], ["--goals"])
goals = intro or legacy
arena = goals or sys.argv[1:2] == ["--arena"]
echo = arena or sys.argv[1:2] == ["--many"]
scale = echo or sys.argv[1:2] == ["--scale"]
args = sys.argv[2:] if scale else sys.argv[1:]
default = ("holtrace-goals-legacy" if legacy else "holtrace-goals-intro" if "--intro" in sys.argv else "holtrace-goals" if goals else "requests-arena" if arena else
           "requests-many" if echo else "requests-large" if scale else "requests")
exe = Path(args[0]) if args else root / "build" / default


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
    return int(addr, 16)


code = section(root / "build" / "requests.o", ".text")[1]
literal = (root / "proof" / "rq_x86.ml").read_text().split("let RQ_RUNTIME_EXEC")[0]
if code != bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal)):
    raise SystemExit("requests.o differs from the HOL byte literal")


def instructions(program):
    table = bytearray()
    for line in (root / "src" / program).read_text().splitlines():
        match = re.fullmatch(r"RQ\((\d+),(\d+),(\d+)\)", line)
        if not match:
            raise SystemExit(f"bad program row {line!r}")
        table += struct.pack("<HHHH", *map(int, match.groups()), 0)
    return table


program = "intro.inc" if intro else "goals.inc" if goals else "echo.inc" if echo else "scale.inc" if scale else "requests.inc"
table = instructions(program)
entry = check("rq_check", ".text", code)
if goals:
    general = instructions("intro_general.inc" if intro else "general.inc")
    if len(general) != 8*(9318 if intro else 9326):
        raise SystemExit("unexpected length of the general program")
    check("general_program", ".rodata", general.ljust(8*9467, b"\0"))
if scale:
    if len(table) != 8*(9250 if intro else 9080 if goals else 8872 if echo else 8538):
        raise SystemExit("unexpected length of the comparison program")
    table.extend(bytes(8*9467-len(table)))
check("program", ".rodata", table)
if scale:
    relay = section(root / "build" / "scale_relay.o", ".text")[1]
    literal = (root / "proof" / "scale_relay.ml").read_text().split("let HT_SCALE_RELAY_EXEC")[0]
    if relay != bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal)):
        raise SystemExit("scale_relay.o differs from the HOL byte literal")
    ip = check("ht_scale_relay", ".ht_scale", relay)
    image = (root / "build" / "verified-holtrace.image").read_bytes()
    if sha256(image).hexdigest() != "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f":
        raise SystemExit("changed streaming engine")
    if intro:
        image = (root / "build" / "intro.image").read_bytes()
        if sha256(image).hexdigest() != "f2b41c2d5838a168b634357fe2705e5e4c5ae2e062ed1cbbe440de0367a5f72e":
            raise SystemExit("changed declaration engine")
    if check("ht_class_data", ".ht_scale", image) != ip + 64:
        raise SystemExit("unexpected jump target")
    if arena:
        setup = section(root / "build" / "reserve.o", ".text")[1]
        literal = (root / "proof" / "reserve_code.ml").read_text().split("let HT_RESERVE_EXEC")[0]
        if setup != bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal)):
            raise SystemExit("reserve.o differs from the HOL byte literal")
        ip -= len(setup)
        if check("ht_reserve", ".ht_scale", setup) != ip:
            raise SystemExit("setup must fall through to the relay")
    base, data = section(exe, ".ht_scale")
    if data[ip-base-5:ip-base] != b"\xe8" + struct.pack("<i", entry-ip):
        raise SystemExit("rq_check call missing immediately before continuation")
