/* Check one substitution pair. Retry the original pair when needed,
   with all assignments made so far. SysV: nodes, node types, book,
   pattern ID, candidate ID, general path. Its two header words point
   to the temporary traversal area and the same book. */
.text
.p2align 5
.globl ht_bin_walk
.type ht_bin_walk,@function
ht_bin_walk:
    push %rdi
    push %rsi
    push %rcx
    push %r8
    push %r9
    mov -16(%r9), %r9
    call .Lmatch
    pop %r9
    pop %r8
    pop %rcx
    pop %rsi
    pop %rdi
    cmp $2, %eax
    jne .Ldone
    mov %rcx, %rdx
    mov %r8, %rcx
    mov %r9, %r8
    mov -8(%r9), %r9
    mov (%r9), %r9
    jmp .Lgeneral
.Ldone:
    ret
.size ht_bin_walk,.-ht_bin_walk
.Lmatch:
    .incbin "build/bin_match.bin"
.Lgeneral:
    .incbin "build/bin_general.bin"
.section .note.GNU-stack,"",@progbits
