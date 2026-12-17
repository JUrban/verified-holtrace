/* System V AMD64. uint64_t ht_walk(bytes, length, table, initial_state).
   The fourth argument is zero-extended. Table layout is [state][octet]. */
.text
.global ht_walk
.type ht_walk,@function
ht_walk:
    mov %rcx, %rax
.Ltest:
    test %rsi, %rsi
    jz .Ldone
    movzbq (%rdi), %rcx
    shl $8, %rax
    add %rcx, %rax
    movzbq (%rdx,%rax), %rax
    inc %rdi
    dec %rsi
    jmp .Ltest
.Ldone:
    ret
.size ht_walk, .-ht_walk
.section .note.GNU-stack,"",@progbits
