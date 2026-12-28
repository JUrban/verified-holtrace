#!/usr/bin/env python3
"""Compare the program in the executable to the two inputs of the HOL proof."""

from hashlib import sha256
from pathlib import Path
from intro import BASE, IMAGE, LARGE_BASE, LARGE_IMAGE
import re
import struct
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
large = sys.argv[1:2] == ["--goals-large"]
sheet = large or sys.argv[1:2] == ["--goals"]
legacy = sys.argv[1:2] == ["--legacy"]
intro = sheet or sys.argv[1:2] == ["--intro"]
goals = intro or legacy
arena = goals or sys.argv[1:2] == ["--arena"]
echo = arena or sys.argv[1:2] == ["--many"]
scale = echo or sys.argv[1:2] == ["--scale"]
args = sys.argv[2:] if scale else sys.argv[1:]
default = ("holtrace-goals-large" if large else "holtrace-goals-legacy" if legacy else "holtrace-goals-intro" if "--intro" in sys.argv else "holtrace-goals" if goals else "requests-arena" if arena else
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


rows = 9775 if sheet else 9467
code = section(root / "build" / ("sheet-rq.o" if sheet else "requests.o"), ".text")[1]
literal = (root / "proof" / "rq_x86.ml").read_text().split("let RQ_RUNTIME_EXEC")[0]
if sheet:
    # Read the runtime immediate from the same private-tree diff as HOL.
    patch = (root / "scripts/catalog.patch").read_text().split("--- a/proof/rq_x86.ml")[1].split("--- a/")[0]
    old, new = [[ln[1:] for ln in patch.splitlines() if ln.startswith(sign+"  0x")] for sign in "-+"]
    if len(old) != 1 or len(new) != 1 or literal.count(old[0]) != 1:
        raise SystemExit("unexpected runtime specialization")
    literal = literal.replace(old[0], new[0])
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


program = "sheet.inc" if sheet else "intro.inc" if intro else "goals.inc" if goals else "echo.inc" if echo else "scale.inc" if scale else "requests.inc"
table = instructions(program)
entry = check("rq_check", ".text", code)
if sheet:
    prefix = section(root / "build" / "sheet.o", ".text")[1]
    literal = (root / "proof/sheet_code.ml").read_text().split("let HT_SHEET_EXEC")[0]
    if prefix != bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal)):
        raise SystemExit("sheet.o differs from the HOL byte literal")
    start = check("ht_sheet_start", ".text", prefix)
    if start + len(prefix) != entry:
        raise SystemExit("declaration scan must fall through to rq_check")
    builder = section(root / "build" / "deck.o", ".text")[1]
    literal = (root / "proof/deck.ml").read_text().split("let HT_DECK_EXEC")[0]
    if builder != bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal)):
        raise SystemExit("deck.o differs from the HOL byte literal")
    entry = check("ht_deck_start", ".text", builder)
    if entry + len(builder) != start:
        raise SystemExit("descriptor builder must fall through to ht_sheet_start")
if goals:
    general = instructions("intro_general.inc" if intro else "general.inc")
    if len(general) != 8*(9318 if intro else 9326):
        raise SystemExit("unexpected length of the general program")
    check("general_program", ".rodata", general.ljust(8*rows, b"\0"))
if scale:
    if len(table) != 8*(9775 if sheet else 9250 if intro else 9080 if goals else 8872 if echo else 8538):
        raise SystemExit("unexpected length of the comparison program")
    table.extend(bytes(8*rows-len(table)))
check("program", ".rodata", table)
if scale:
    relay = section(root / "build" / "scale_relay.o", ".text")[1]
    literal = (root / "proof" / "scale_relay.ml").read_text().split("let HT_SCALE_RELAY_EXEC")[0]
    if relay != bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal)):
        raise SystemExit("scale_relay.o differs from the HOL byte literal")
    ip = check("ht_scale_relay", ".ht_scale", relay)
    source = "checker-large" if large else "verified-holtrace"
    image = (root / "build" / (source + ".image")).read_bytes()
    if sha256(image).hexdigest() != (LARGE_BASE if large else BASE):
        raise SystemExit("changed streaming engine")
    if intro:
        source = "intro-large" if large else "intro"
        image = (root / "build" / (source + ".image")).read_bytes()
        if sha256(image).hexdigest() != (LARGE_IMAGE if large else IMAGE):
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
        raise SystemExit("checker call missing immediately before continuation")
