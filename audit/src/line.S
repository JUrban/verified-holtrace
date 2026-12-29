/* One printable record followed by LF. RAX = length excluding LF,
   RDX = bytes after LF, RDI points to them. UINT64_MAX rejects. */
.text
.global ht_line
.type ht_line,@function
ht_line:
    xor %eax,%eax
    mov %rsi,%rdx
.Lloop:
    test %rdx,%rdx
    je .Lbad
    movzbq (%rdi),%rcx
    inc %rdi
    dec %rdx
    cmp $10,%rcx
    je .Ldone
    sub $32,%rcx
    cmp $94,%rcx
    ja .Lbad
    inc %rax
    jmp .Lloop
.Lbad:
    mov $-1,%rax
.Ldone:
    ret
.size ht_line, .-ht_line
.section .note.GNU-stack,"",@progbits
