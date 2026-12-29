/* Right fold over R11 type IDs in wire order at RBP. The innermost
   key in RCX is Bool (0) for both stamps and argument lists.
   Prefixing Ind and the stamp ID builds the whole application.
   The caller checks all operands, their order and the list bounds. */
.text
.global ht_tychain
.type ht_tychain,@function
ht_tychain:
.Lnext:
    call .Lbuild
    test %rax,%rax
    je .Lexit
    test %r11,%r11
    je .Lexit
    dec %r11
    mov (%rbp,%r11,8),%rcx
    shl $31,%rcx
    add %rax,%rcx
    movabs $0x8000000000000000,%rax
    add %rax,%rcx
    jmp .Lnext
.Lexit:
    ret
.Lbuild:
    .incbin "build/tybuild.bin"
.size ht_tychain, .-ht_tychain
.section .note.GNU-stack,"",@progbits
