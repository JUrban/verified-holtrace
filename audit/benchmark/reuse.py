"""Build a diagnostic with a named-key hook. Never use as a checker."""
from hashlib import sha256
from pathlib import Path

wide = Path('build/typed-wide.bin').read_bytes()
if sha256(wide).hexdigest() != '7ea120b8a9addc1c5ee13081eeecec077ba4452849c371617237c17ccf86639a':
    raise ValueError('unexpected wide code')
bind = bytearray(Path('build/bindcode.bin').read_bytes())
bind[12:16] = bytes.fromhex("ffffff0f")
if len(bind) != 77 or wide.count(bind) != 18:
    raise ValueError('unexpected interner')
pieces = wide.split(bind)
Path('build/reuse-bind.bin').write_bytes(bind)
prefix, _ = Path("src/inference.S").read_text().split("ht_inference:\n")
with Path("build/reuse.S").open("w") as out:
    out.write(prefix + "ht_inference:\n")
    start = 0
    for piece in pieces[:-1]:
        print(f'    .incbin "build/typed-wide.bin",{start},{len(piece)}', file=out)
        print('    jmp .Lhook\n    .fill 72,1,0x90', file=out)
        start += len(piece)+77
    print(f'    .incbin "build/typed-wide.bin",{start}', file=out)
    print('''.Lhook:
    cmp reuse_base(%rip),%rdi
    je .Lreuse
    .incbin "build/reuse-bind.bin"
.Lreuse:
    push %rbp
    mov %rsp,%rbp
    push %rdi
    push %rsi
    push %rcx
    push %r11
    and $-16,%rsp
    call reuse_insert
    lea -32(%rbp),%rsp
    pop %r11
    pop %rcx
    pop %rsi
    pop %rdi
    pop %rbp
    ret
.size ht_inference,.-ht_inference
.section .note.GNU-stack,"",@progbits''', file=out)

launch = Path("src/typed_launch.c").read_text()
a = launch.index("static struct ht_pool pool(")
b = launch.index("    sampling(1);")
c = launch.index("    const char *context=")
launch = (launch[:a] + '#include "reuse.h"\n' + launch[a:b] +
          '    reuse_init(s.rules.decl.terms.records);\n' + launch[b:c] +
          '    reuse_done(ctx.ext.checker.core.rules.decl.terms.used,goal.words==ht_fermat);\n    return 0;\n}\n')
Path('build/reuse.c').write_text(launch)
