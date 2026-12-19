"""Experimental compact build. Append binder-free projections directly.

The ordinary checker and proof builds do not use this script. Keep the
original linked offsets. In the default experiment, redirect ht_project
and three cache reads that need physical IDs. With --mask, keep all
cache reads and replace only the 744 bytes of ht_project.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

base = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(base/"scripts"))
import compact
import wide


def edit(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected a unique match for {old!r}")
    return text.replace(old, new)


def tag_project(src):
    # Bits 0..30 are always the dense physical ID. Cache bit 31
    # distinguishes a named origin containing an abstraction.
    src = edit(src, "    je .Lemit", "    je .Ldirect")
    src = edit(src, "    mov (%r8,%rsi,4),%esi", """    mov (%r8,%rsi,4),%esi
    mov %esi,%r10d
    or %eax,%r10d
    btr $31,%esi
    btr $31,%eax""")
    src = edit(src, "    jmp .Lpack", """    shl $31,%rsi
    add %rax,%rsi
    test %r10d,%r10d
    js .Lemit
    jmp .Ldirect""")
    src = edit(src, ".Llam:", ".Llam:\n    btr $31,%eax")
    src = edit(src, ".Lemit:", """.Ldirect:
    mov LP_USED(%rdi),%rax
    cmp LP_CAP(%rdi),%rax
    jae .Linvalid
    mov %rax,%r9
    shl $4,%r9
    add LP_RECORDS(%rdi),%r9
    mov %rsi,(%r9)
    movq $0,8(%r9)
    inc %rax
    mov %rax,LP_USED(%rdi)
    mov LP_MASKS(%rdi),%rcx
    mov %edx,(%rcx,%rax,4)
    jmp .Lcache
.Lemit:""")
    src = edit(src, "    inc %rbx", """    bts $31,%eax
.Lcache:
    inc %rbx""")
    return src.replace("rawclose.bin", "direct-close.bin")


def mask_project(src):
    # A lambda always raises bit 31. So does one in 32 free variables.
    # Such collisions cost a probe but leave every cache ID unchanged.
    src = edit(src, "    je .Lemit", "    je .Ldirect")
    src = edit(src, "    mov %r13,%rsi", "    bts $31,%edx\n    mov %r13,%rsi")
    src = edit(src, "    jmp .Lemit", "    jmp .Lclassify")
    src = edit(src, ".Lemit:", """.Lclassify:
    test %edx,%edx
    js .Lemit
.Ldirect:
    mov LP_USED(%rdi),%rax
    cmp LP_CAP(%rdi),%rax
    jae .Linvalid
    mov %rax,%r9
    shl $4,%r9
    add LP_RECORDS(%rdi),%r9
    mov %rsi,(%r9)
    movq $0,8(%r9)
    inc %rax
    mov %rax,LP_USED(%rdi)
    mov LP_MASKS(%rdi),%rcx
    mov %edx,(%rcx,%rax,4)
    jmp .Lcache
.Lemit:""")
    src = edit(src, "    inc %rbx", ".Lcache:\n    inc %rbx")
    # Use the copy of the interner already present at the end of close.
    return edit(src, '''    .incbin "build/rawclose.bin"
.Lintern:
    .incbin "build/rawlintern.bin"''', '''    .incbin "build/direct-close.bin"
    .set .Lintern, .-123
    .org 744,0x90''')


def mask_close(src):
    src = close(src)
    src = edit(src, "    jc .Lkey", "    jc .Lbitlam")
    return edit(src, ".Lkey:", """    jmp .Lkey
.Lbitlam:
    bts $31,%edx
.Lkey:""")


def close(src):
    # Keep the original key in R15 and the original ID in the high
    # half of R12. Even a mask hit can leave a compound node unchanged.
    src = edit(src, "    mov %rdx,%r12", """    mov %rdx,%r12
    shl $32,%rsi
    or %rsi,%r12""")
    src = edit(src, "    mov %eax,%r15d\n    and $0x7fffffff,%r15d", "    mov %rax,%r15")
    src = edit(src, "    mov %r15,%rsi\n    mov %r12,%rdx", """    mov %r15d,%esi
    and $0x7fffffff,%esi
    mov %r12d,%edx""")
    return edit(src, "    call .Lintern", """    cmp %r15,%rsi
    jne .Lchanged
    mov %r12,%rax
    shr $32,%rax
    jmp .Lpop
.Lchanged:
    call .Lintern""")


def wrapper(root, mask):
    build = root/"build"
    body = (build/"typed.bin").read_bytes()
    if len(body) != 25981:
        raise ValueError("unexpected body")
    def site(name, offset, expected):
        blob = (build/f"raw{name}.bin").read_bytes()
        if body.count(blob) != 1 or not blob[offset:].startswith(bytes.fromhex(expected)):
            raise ValueError(f"unexpected instructions in {name}")
        return body.index(blob)+offset
    start = site("project", 0, "5341544155")
    if mask:
        project = (build/"direct-project.bin").read_bytes()
        binder = (build/"rawlintern.bin").read_bytes()
        if len(project) != 744 or len(binder) != 123 or project.count(binder) != 1:
            raise ValueError("unexpected in-place projection")
        return (root/"src/inference.S").read_text().split("ht_inference:\n")[0]+f"""ht_inference:
    .incbin "build/typed.bin",0,{start}
    .incbin "build/direct-project.bin"
    .incbin "build/typed.bin",{start+744}
.size ht_inference, .-ht_inference
.section .note.GNU-stack,"",@progbits
"""
    bind = site("sbind", 0x45, "418b0481478b34b1")
    compare = site("scompare", 0x34, "468b0c88468b1490")
    tcompare = body.index(body[compare:compare+8])
    if tcompare != 8667 or body.count(body[compare:compare+8]) != 2:
        raise ValueError("unexpected type comparison")
    prefix = (root/"src/inference.S").read_text().split("ht_inference:\n")[0]
    return prefix+f"""ht_inference:
    .incbin "build/typed.bin",0,{start}
    jmp .Lproject
    .incbin "build/typed.bin",{start+5},{tcompare-start-5}
    call .Lcompare
    .fill 3,1,0x90
    .incbin "build/typed.bin",{tcompare+8},{bind-tcompare-8}
    call .Lbind
    .fill 3,1,0x90
    .incbin "build/typed.bin",{bind+8},{compare-bind-8}
    call .Lcompare
    .fill 3,1,0x90
    .incbin "build/typed.bin",{compare+8}
.Lbind:
    .incbin "build/typed.bin",{bind},8
    btr $31,%eax
    btr $31,%r14d
    ret
.Lcompare:
    .incbin "build/typed.bin",{compare},8
    btr $31,%r9d
    btr $31,%r10d
    ret
.Lproject:
    .incbin "build/direct-project.bin"
.size ht_inference, .-ht_inference
.section .note.GNU-stack,"",@progbits
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mask", action="store_true")
    mask = parser.parse_args().mask
    prefix = "mask" if mask else "origin"
    root = Path(tempfile.mkdtemp(prefix="direct-", dir=base/"build"))
    print(root, flush=True)
    for name in ("scripts", "benchmark", "src", "tests", "proof"):
        shutil.copytree(base/name, root/name)
    shutil.copy(base/"Makefile", root)
    wide.specialize(root)
    compact.specialize(root)

    def call(*cmd):
        subprocess.run(cmd, check=True, cwd=root)
    call("make", "-j2", "build/typed")
    build = root/"build"
    for name, transform in [("close", mask_close if mask else close),
                            ("project", mask_project if mask else tag_project)]:
        path = "build/direct-"+name
        (root/(path+".S")).write_text(transform((root/f"src/{name}.S").read_text()))
        call("gcc", "-Isrc", "-c", "-o", path+".o", path+".S")
        call("objcopy", "-O", "binary", "-j", ".text", path+".o", path+".bin")
    (build/"direct.S").write_text(wrapper(root, mask))
    # Both builds have an optional identical graph dump at return.
    launcher = (root/"src/typed_launch.c").read_text()
    launcher = edit(launcher, "int main(", '#include "direct.h"\nint main(')
    launcher = edit(launcher, "    sampling(0);", """    sampling(0);
    if (accepted==1 && getenv("HT_DUMP")) dump_projection(&ctx.ext.checker.projection);""")
    (build/"direct.c").write_text(launcher)
    with (root/"Makefile").open("a") as out:
        for label, flags, asm in [("control", "-DHT_MODEL_MASK" if mask else "", "src/inference.S"),
                                  ("direct", "" if mask else "-DHT_DIRECT", "build/direct.S")]:
            print(f"""
build/{label}: build/direct.c {asm}
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -Isrc -Ibenchmark -DHT_WIDE -DHT_THP -DHT_TYPED_DRIVER {flags} -o $@ $^ src/classes.S
	objcopy -O binary -j .ht_inference $@ $@.bin""", file=out)
    call("make", "build/control", "build/direct")
    if (build/"typed.bin").read_bytes() != (build/"control.bin").read_bytes():
        raise ValueError("changed control instructions")
    shutil.copy(build/"direct", build/"typed")
    for item in ("prime.50", "fermat-pruned.50"):
        if (base/"build"/item).exists():
            (build/item).symlink_to(base/"build"/item)
    call("python3", "tests/typed.py", *(["--prime"] if (build/"prime.50").exists() else []))
    if (build/"fermat-pruned.50").exists():
        call("python3", "tests/anchors.py")
    for label in ("control", "direct"):
        for suffix in ("", ".bin"):
            shutil.copy(build/(label+suffix), base/"build"/(prefix+"-"+label+suffix))


if __name__ == "__main__":
    main()
