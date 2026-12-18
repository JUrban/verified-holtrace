/* RCX is the domain ID, RAX the range ID. Return their arrow
   in RAX, zero on exhaustion. Preserve R11 and the outer registers. */
.text
.global ht_tyfun
.type ht_tyfun,@function
ht_tyfun:
    shl $31,%rcx
    add %rax,%rcx
    movabs $0x8000000000000000,%rax
    add %rax,%rcx
    .incbin "build/tybuild.bin"
.size ht_tyfun, .-ht_tyfun
.section .note.GNU-stack,"",@progbits
