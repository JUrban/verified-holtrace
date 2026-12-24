/* Type records, declared type ID, choice flag (0 for =, 1 for @).
   Return a packed term key for the requested primitive or zero.
   Equality is A -> (A -> Bool), choice is (A -> Bool) -> A. */
.text
.global ht_primitive
.type ht_primitive,@function
ht_primitive:
    call .Lunfun
    test %rax,%rax
    je .Lbad
    mov %rdx,%r8
    test %rdx,%rdx
    mov %rcx,%rsi
    cmovne %rax,%rsi
    mov %rax,%rdx
    cmovne %rcx,%rdx
    call .Lpredicate
    test %rax,%rax
    je .Lbad
    shl $31,%r8
    movabs $0x4000000000000000,%rax
    add %r8,%rax
    add %rdx,%rax
    ret
.Lbad:
    xor %eax,%eax
    ret
.Lpredicate:
    .incbin "build/predicatecode.bin"
.set .Lunfun, .Lpredicate+31
.size ht_primitive, .-ht_primitive
.section .note.GNU-stack,"",@progbits
