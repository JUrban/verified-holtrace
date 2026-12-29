/* Fused exact-key search and append. RAX traverses the chain and doubles
   as the failure result. R9 holds the old head through all collisions. */
.text
.p2align 5
.global ht_intern_fast
.type ht_intern_fast,@function
ht_intern_fast:
    mov (%r8),%rax
    mov %rax,%r9
.Lprobe:
    test %rax,%rax
    je .Lmiss
    lea -2(%rax,%rax),%r10
    cmp (%rdi,%r10,8),%rcx
    je .Ldone
    mov 8(%rdi,%r10,8),%rax
    jmp .Lprobe
.Lmiss:
    cmp %rdx,%rsi
    jae .Ldone
    lea (%rsi,%rsi),%rdx
    mov %rcx,(%rdi,%rdx,8)
    mov %r9,8(%rdi,%rdx,8)
    lea 1(%rsi),%rax
    mov %rax,(%r8)
.Ldone:
    ret
.size ht_intern_fast, .-ht_intern_fast
.section .note.GNU-stack,"",@progbits
