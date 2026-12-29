/* System V AMD64. Intern all nonempty suffixes, shortest first.
   RDI bytes, RSI length, RDX records, RCX used, R8 capacity, R9 heads.
   RAX = exact name ID or zero, RDX = distinct suffix count on success.
   A failed insertion may have already interned shorter suffixes. */
.text
.p2align 5
#ifdef HT_QUALIFY
#define ht_name ht_qualify
#endif
.global ht_name
.type ht_name,@function
ht_name:
    push %rbx
    push %rbp
    push %r12
    mov %rdi,%rbx
    lea (%rdi,%rsi),%r11
    mov %rdx,%rdi
    mov %rcx,%rsi
    mov %r8,%r12
    mov %r9,%rbp
    xor %eax,%eax
.Lloop:
    cmp %rbx,%r11
    je .Lout
    dec %r11
    movzbl (%r11),%ecx
    shl $8,%rax
    add %rax,%rcx
    mov %r12,%rdx
    mov %rbp,%r8
    call .Lbind
    cmp %rax,%rsi
    cmovb %rax,%rsi
    test %rax,%rax
    jne .Lloop
.Lout:
#ifdef HT_QUALIFY
    /* A nonempty term name gets one more suffix key. R14 holds
       the namespace byte, shared by every use of this symbol. */
    test %rax,%rax
    je .Lfinish
    shl $8,%rax
    lea (%rax,%r14),%rcx
    mov %r12,%rdx
    mov %rbp,%r8
    call .Lbind
    cmp %rax,%rsi
    cmovb %rax,%rsi
.Lfinish:
#endif
    mov %rsi,%rdx
    pop %r12
    pop %rbp
    pop %rbx
    ret
.Lbind:
    .incbin "build/bindcode.bin"
.size ht_name, .-ht_name
.section .note.GNU-stack,"",@progbits
