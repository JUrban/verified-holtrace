"""Temporary hash variants for comparing table locality on complete proofs.

Each 77-byte binder jumps to the same subroutine in the trailer. The
control does this too. Keep all original calls, seeds, initialization,
capacity checks, residue tests and full-key comparisons.
"""
from pathlib import Path
import hashlib
import re
import shutil
import subprocess
import tempfile

build = Path("build")
core = (build/"typed-mask-start.bin").read_bytes()
if hashlib.sha256(core).hexdigest() != "089bf820eb4718f2aea8d46927cef010f2cd30644adcc7fb242a9f7c6776fae8":
    raise ValueError("unexpected projection candidate")
folder = Path(tempfile.mkdtemp(prefix="locality-", dir=build))
print(folder, flush=True)
src = Path("src/compact.S").read_text().split("ht_bind:\n")[1].split(".size")[0]
regular, body = src.split("    and %edx,%eax\n")
body = "    and %edx,%eax\n"+body.replace("jae ht_bind+3", "jae .Lexhausted")
body += ".Lexhausted:\n    xor %eax,%eax\n    ret\n"
# The low 32 bits of k<<1 are 2*b. The low 32 bits of k>>30
# are 2*a plus the top bit of b. Compare these as unsigned.
larger = """    mov %rcx,%rax
    shr $30,%rax
    lea (%rcx,%rcx),%r9d
    cmp %r9d,%eax
    cmovb %r9d,%eax
    shr %eax
"""
mix = """    imul $0x61c3c031,%rcx,%r9
    shr $36,%r9
    and $1023,%r9d
    add %r9d,%eax
"""
low = """    mov %rcx,%r9
    shr $31,%r9
    add %ecx,%r9d
    and $1023,%r9d
    add %r9d,%eax
"""
regions = {
    "control": "",
    "sum": "    mov %rcx,%rax\n    shr $31,%rax\n    add %ecx,%eax\n",
    "low": larger+low,
    "mix": larger+mix,
}
# All variants call the same code for keys with a clear high bit,
# including the two seeded type records 0 and 1.
asm = Path("src/startcall.S").read_text()
prologue, epilogue = asm.split('    .incbin "build/typed-compact.bin"')
subprocess.run(["gcc", "-c", "-o", folder/"compact.o", "src/compact.S"], check=True)
subprocess.run(["objcopy", "-O", "binary", "-j", ".text", folder/"compact.o",
                folder/"compact.bin"], check=True)
code = (folder/"compact.bin").read_bytes()
if len(code) != 77 or core.count(code) != 17:
    raise ValueError("unexpected binder locations")
here = 0
for match in re.finditer(re.escape(code), core):
    i = match.start()
    prologue += f"""    .incbin "build/typed-mask-start.bin",{here},{i-here}
    jmp .Lprobe
    .org ht_inference+{i+77},0x90
"""
    here = i+77
prologue += f"""    .incbin "build/typed-mask-start.bin",{here}
    .balign 64,0x90
.Lprobe:
"""
for name, prefix in regions.items():
    probe = ""
    if prefix:
        probe = ("    test %rcx,%rcx\n    jns .Lregular\n"+prefix+
                 "    and $0xfffffff,%eax\n    jmp .Lbody\n.Lregular:\n")
    code = prologue+probe+regular+".Lbody:\n"+body+epilogue
    (folder/"linked.S").write_text(code)
    out = build/("local-"+name)
    with (folder/"link.mk").open("w") as f:
        print(f"""include Makefile
new-checker:
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_THP -o {out} src/typed_launch.c {folder}/linked.S
	objcopy -O binary -j .ht_start {out} {out}.image""", file=f)
    subprocess.run(["make", "-f", folder/"link.mk", "new-checker"], check=True)
    actual = Path(str(out)+".image").read_bytes()
    if actual[:640] != (build/"typed-mask-start.image").read_bytes()[:640]:
        raise ValueError("startup changed")
    if name == "control":
        (folder/"tests").symlink_to(Path("tests").resolve())
        (folder/"build").mkdir()
        (folder/"build/prime.50").symlink_to((build/"prime.50").resolve())
    shutil.copy(out, folder/"build/typed")
    subprocess.run(["python3", "tests/typed.py", "--prime"], cwd=folder, check=True)
    subprocess.run(["python3", "tests/anchors.py", out], check=True)
