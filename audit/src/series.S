/* Inner loop shared by claim and substitution lists. R12 and R13 hold
   the classification table and count. R14 and R15 hold the destination
   and capacity in words. RBP counts written slots, RBX is the input end.
   A failed decode can leave an initialized prefix in scratch storage. */
.text
.global ht_series
.type ht_series,@function
ht_series:
.Lnext:
    test %rsi,%rsi
    je .Ldone
    cmp %r15,%rbp
    jae .Lbad
    mov %r12,%rdx
    mov %r13,%rcx
    call .Lslot
    cmp $-1,%rdx
    je .Lbad
    mov %rax,(%r14,%rbp,8)
    inc %rbp
    mov %rdx,%rsi
    mov %rbx,%rdi
    sub %rsi,%rdi
    jmp .Lnext
.Ldone:
    mov %rbp,%rax
    ret
.Lbad:
    mov $-1,%rax
    ret
.Lslot:
    .incbin "build/slotcode.bin"
.size ht_series, .-ht_series
.section .note.GNU-stack,"",@progbits
