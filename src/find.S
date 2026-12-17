/* System V AMD64. RDI base of immutable {key, link} records,
   RSI one-based bucket head, RDX key. Caller maintains a finite chain.
   RAX = exact-key record ID or zero at the end of the chain. */
.text
.p2align 5
.global ht_find64
.type ht_find64,@function
ht_find64:
.Lloop:
    mov %rsi,%rax
    test %rsi,%rsi
    je .Ldone
    lea -2(%rsi,%rsi),%rcx
    cmp (%rdi,%rcx,8),%rdx
    je .Ldone
    mov 8(%rdi,%rcx,8),%rsi
    jmp .Lloop
.Ldone:
    ret
.size ht_find64, .-ht_find64
.section .note.GNU-stack,"",@progbits
