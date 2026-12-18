/* Exercise the actual return registers from the linked guard. */
.text
.global test_ainsert
.type test_ainsert,@function
test_ainsert:
    push %rbx
    push %rbp
    push %r12
    push %r13
    push %r14
    push %r15
    push %r9
    mov %rdx,%rbx
    mov %rcx,%r13
    lea (%r8,%r8),%rax
    lea (%r13,%rax,8),%r15
    mov %r8,%rcx
    call ht_acheck@PLT
    test %rax,%rax
    je 1f
    call ht_atypes@PLT
    test %rax,%rax
    je 1f
    call ht_ainsert@PLT
1:
    pop %r9
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbp
    pop %rbx
    ret
.size test_ainsert, .-test_ainsert
.section .note.GNU-stack,"",@progbits
