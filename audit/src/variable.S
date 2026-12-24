/* d payload: type reference followed by a nonempty variable name.
   First five arguments as ht_fetch32. Stack holds term slots, used,
   limit, term records, distinct count, capacity, heads, name records,
   distinct suffix count, capacity and heads. Return term count in RAX,
   updated name count in R11. Zero RAX rejects. */
.text
#ifdef HT_QUALIFY
#define ht_variable ht_qvar
#endif
.global ht_variable
.type ht_variable,@function
ht_variable:
    lea (%rdi,%rsi),%r9
    push %r9
    call .Lfetch
    pop %rdi
    cmp $-1,%rdx
    je .Lreject
    sub %rdx,%rdi
    mov %rdx,%rsi
    mov 64(%rsp),%rdx
    mov 72(%rsp),%rcx
    mov 80(%rsp),%r8
    mov 88(%rsp),%r9
    push %rax
    call .Lname
    pop %r9
    test %rax,%rax
    je .Lreject
    mov %rdx,%r11
    shl $31,%rax
    lea (%rax,%r9),%rcx
    mov 32(%rsp),%rdi
    mov 40(%rsp),%rsi
    mov 48(%rsp),%rdx
    mov 56(%rsp),%r8
    .incbin "build/atomcode.bin"
.Lreject:
    xor %eax,%eax
    ret
.Lfetch:
    .incbin "build/fetchcode.bin"
.Lname:
#ifdef HT_QUALIFY
    .incbin "build/qualifycode.bin"
#else
    .incbin "build/namecode.bin"
#endif
.size ht_variable, .-ht_variable
.section .note.GNU-stack,"",@progbits
