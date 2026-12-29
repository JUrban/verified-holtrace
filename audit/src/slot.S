/* Return an absolute zero-based array position in RAX. The suffix length
   in RDX is UINT64_MAX on failure, in which case RAX is unspecified. */
.text
.p2align 5
.global ht_slot32
.type ht_slot32,@function
ht_slot32:
    push %rcx
    call .Lindex
    pop %rcx
    not %rax
    add %rcx,%rax
    ret
.Lindex:
    .incbin "build/indexcode.bin"
.size ht_slot32, .-ht_slot32
.section .note.GNU-stack,"",@progbits
