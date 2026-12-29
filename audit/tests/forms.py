"""Classify the two linked x86 regions and select bounded native test cases."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile

mask = sys.argv[1:2] == ["--mask"]
fused = sys.argv[1:2] == ["--fused"]
checker = fused or sys.argv[1:2] == ["--checker"]
quartet = checker or sys.argv[1:2] == ["--quartet"]
marker = quartet or sys.argv[1:2] == ["--marker"]
refs = marker or sys.argv[1:2] == ["--refs"]
late = refs or sys.argv[1:2] == ["--late"]
frame = late or sys.argv[1:2] == ["--frame"]
near = frame or sys.argv[1:2] == ["--near"]
if fused:
    del sys.argv[1]
    image = Path("build/checker-fused.image").read_bytes()
    core = Path("build/checker-fused.bin").read_bytes()
    expected = "9694458574115110f84344dc471459ce122374d9fe0c488f3e79721b0bf3b11f"
elif checker:
    del sys.argv[1]
    image = Path("build/verified-holtrace.image").read_bytes()
    core = Path("build/verified-holtrace.bin").read_bytes()
    expected = "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f"
elif quartet:
    del sys.argv[1]
    image = Path("build/typed-quartet-start.image").read_bytes()
    core = Path("build/typed-quartet-start.bin").read_bytes()
    expected = "7bb1667bef311885d89290b543c0bac2db1492a6626c4929f5070b1fd643efc3"
elif marker:
    del sys.argv[1]
    image = Path("build/typed-marker-start.image").read_bytes()
    core = Path("build/typed-marker-start.bin").read_bytes()
    expected = "6bf2b259bdbb67d4ea9e40fe3e62d3db2975ca60a6789262456bdfbec835aee9"
elif refs:
    del sys.argv[1]
    image = Path("build/typed-refs-start.image").read_bytes()
    core = Path("build/typed-refs-start.bin").read_bytes()
    expected = "44347f7a37566b3f1c4cca6981e698a4abd3aff4aa8066c1b963baac2a1677a2"
elif late:
    del sys.argv[1]
    image = Path("build/typed-late-start.image").read_bytes()
    core = Path("build/typed-late-start.bin").read_bytes()
    expected = "83db34c2f53ba4ac31f5f4c63bea1406f17d72f442d8d2e985c180b7256e4092"
elif frame:
    del sys.argv[1]
    image = Path("build/typed-frame-start.image").read_bytes()
    core = Path("build/typed-frame-start.bin").read_bytes()
    expected = "60cb8cf93942531ed1f4bb9c970923841c080802a221a6c024ba8032dbf5d63b"
elif near:
    del sys.argv[1]
    image = Path("build/typed-near-start.image").read_bytes()
    core = Path("build/typed-near-start.bin").read_bytes()
    expected = "2c2026f327b537db4eab1a487537d02436e0038ac28487badec47331994ee4e8"
elif mask:
    del sys.argv[1]
    image = Path("build/typed-mask-start.image").read_bytes()
    core = Path("build/typed-mask-start.bin").read_bytes()
    expected = "7815c641bcebe364abf05560924b757256e3d2e18ff6b2a6a080ee27e668c063"
else:
    image = Path("build/typed-start.image").read_bytes()
    core = Path("build/typed-compact.bin").read_bytes()
    expected = "c42697cd477d2c333d21cf851c3d968b0dcbffe0c048b8f4d9b4362c19192edc"
if (sha256(image).hexdigest() != expected or image[640:] != core or core[0x6349:0x634b] != b"ar"):
    raise ValueError("review the changed code and embedded data before executing samples")


def decode(code, base=0):
    with tempfile.NamedTemporaryFile() as f:
        f.write(code)
        f.flush()
        out = subprocess.check_output(["objdump", "-Dw", "-b", "binary", "-mi386:x86-64",
                                       "-Mintel", f.name], text=True)
    pos = 0
    for line in out.splitlines():
        if "\t" not in line:
            continue
        off, data, insn = line.split("\t")
        raw = bytes.fromhex(data)
        if int(off.strip()[:-1], 16) != pos or not raw or code[pos:pos+len(raw)] != raw:
            raise ValueError(line)
        yield pos + base, raw, " ".join(insn.split("#")[0].split())
        pos += len(raw)
    if pos != len(code):
        raise ValueError("incomplete disassembly")


def form(raw, insn):
    op, _, operands = insn.partition(" ")
    if op.startswith("j") or op == "call":
        return op + (" rel8" if len(raw) == 2 else " rel32")
    if op in ("ret", "nop"):
        return op
    kinds = []
    code = raw[1:] if 0x40 <= raw[0] <= 0x4f else raw
    for arg in operands.split(","):
        if arg.startswith("0x"):
            if raw[0] == 0x66:
                kind = "i16"
            elif op == "movabs":
                kind = "i64"
            elif op in ("bt", "bts", "shl", "shr") or code[0] in (0x2c, 0x3c, 0x80, 0x83, 0x6b, 0xc6):
                kind = "i8"
            else:
                kind = "i32"
        elif arg.startswith("["):
            kind = "rip" if "rip" in arg else "addr"
        elif " PTR " in arg:
            kind = {"BYTE": "m8", "WORD": "m16", "DWORD": "m32", "QWORD": "m64"}[arg.split()[0]]
        elif arg.startswith("xmm"):
            kind = "xmm"
        elif arg.startswith("e") or arg.endswith("d"):
            kind = "r32"
        elif arg.startswith("r") and not arg.endswith("b"):
            kind = "r64"
        elif re.fullmatch("r[0-9]+b|[abcd]l|[sd]il", arg):
            kind = "cl" if op in ("shl", "shr") else "r8"
        elif arg == "1":
            kind = "1"
        else:
            raise ValueError(insn)
        kinds.append(kind)
    return op + " " + ",".join(kinds)


# Only the two one-byte names in the subset handler are inline data.
# Require every direct branch and call to land on an instruction boundary.
def collect():
    groups = defaultdict(list)
    targets = set()
    offsets = set()
    for data, start in [(image[515:640], -125), (core[:0x6349], 0), (core[0x634b:], 0x634b)]:
        for pc, raw, insn in decode(data, start):
            offsets.add(pc)
            key = form(raw, insn)
            if " rel" in key:
                targets.add((start + int(insn.split()[1], 16)) % 2**64)
            groups[key].append((pc, raw, insn))
    # Each inline compact binder branches into the immediate operand
    # of IMUL on overflow. Decode the overlapping XOR and RET as well.
    for off in sorted(targets - offsets):
        if core[off-3:off+4] != bytes.fromhex("4869c131c0c361"):
            raise ValueError(f"unrecognized secondary entry {off:x}")
        for pc, raw, insn in decode(core[off:off+3], off):
            offsets.add(pc)
            groups[form(raw, insn)].append((pc, raw, insn))
    if targets - offsets:
        raise ValueError(targets - offsets)
    return groups


def assemble(text):
    with tempfile.TemporaryDirectory() as d:
        obj, blob = Path(d)/"one.o", Path(d)/"one.bin"
        subprocess.run(["as", "--64", "-o", obj], check=True, text=True,
                       input=".intel_syntax noprefix\n" + text + "\n")
        subprocess.run(["objcopy", "-O", "binary", "-j", ".text", obj, blob], check=True)
        (_, raw, insn), = decode(blob.read_bytes())
        return raw, insn


def samples(key, rows):
    if " rel" in key or key in ("ret", "lea r64,rip", "push r64", "pop r64"):
        return []
    chosen = {}
    for _, raw, insn in rows:
        mode = "reg"
        if " PTR " in insn:
            mode = "mem"
            insn = re.sub(r"\[.*\]", "[rsp+32]", insn)
        if re.search(r"\b(rsp|rip|esp|spl)\b", insn.replace("[rsp+32]", "")):
            continue
        if mode == "mem":
            raw, insn = assemble(insn)
        if form(raw, insn) != key:
            continue
        chosen[raw] = mode
        if key.split()[0] not in ("bt", "bts"):
            break
    if not chosen:
        raise ValueError("no safe example for " + key)
    return [(v, k) for k, v in chosen.items()]


groups = collect()
pool = {"reg": [], "mem": []}
count = core.count(bytes.fromhex("4869c131c0c361"))
if count != (14 if near else 17 if mask else 18):
    raise ValueError("unexpected interner count")
variant = ", fused application" if fused else ", combined checker" if checker else ", four-byte reader" if quartet else ", marker bit 15" if marker else ", shared operand decoder" if refs else ", direct dispatch" if late else ", fused record reader" if frame else ", locality variant" if near else ", mask variant" if mask else ""
print(f"""# Instruction forms in the linked checker{variant}

The {count} compact interners each save three bytes by returning zero on a
full-table miss via `31 c0 c3` (XOR and RET) inside the little-endian
IMUL immediate `0x61c3c031`. The counts include both decodings.
See [the coverage notes](../SOUNDNESS.md#which-x86-instructions-are-used).
""")
print("| Form | Core | Starter | Representative bytes or harness |")
print("|---|---:|---:|---|")
for key, rows in sorted(groups.items()):
    starter = sum(pc < 0 for pc, _, _ in rows)
    cases = samples(key, rows)
    for mode, raw in cases:
        pool[mode].append(raw)
    how = ", ".join(raw.hex() for _, raw in cases)
    if not how:
        how = ("branch" if key.startswith("j") else "stack" if key.startswith(("push", "pop"))
               else "call")
    print(f"| `{key}` | {len(rows)-starter} | {starter} | {how} |")
if len(sys.argv) > 1:
    with Path(sys.argv[1]).open("w") as out:
        for mode, name in (("reg", "iclasses_regreg"), ("mem", "iclasses_simplemem")):
            print("let " + name + " = [", file=out)
            for raw in pool[mode]:
                print(" [" + ";".join(map(str, raw)) + "];", file=out)
            print("];;", file=out)
