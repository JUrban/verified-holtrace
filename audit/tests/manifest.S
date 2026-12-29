.text
.global test_manifest
.type test_manifest,@function
test_manifest:
    push %rbp
    push %r14
    push %r15
    call .Lprefix
    pop %r15
    pop %r14
    pop %rbp
    ret
.Lprefix:
    .incbin "build/rawmanifest.bin"
    cmp $777,%rdi
    jne .Lbad
    cmp $555,%rsi
    jne .Lbad
    mov $1,%eax
    ret
.Lbad:
    xor %eax,%eax
    ret
.size test_manifest,.-test_manifest
.section .note.GNU-stack,"",@progbits
