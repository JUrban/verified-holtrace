/* System V AMD64. Insert or return the existing ID. Same arguments as
   ht_insert64. The embedded finder preserves R8, R9, RDI and RDX. */
.text
.p2align 5
.global ht_intern64
.type ht_intern64,@function
ht_intern64:
    push %rsi
    mov %rdx,%r9
    mov %rcx,%rdx
    mov (%r8),%rsi
    call .Lfind
    mov %rdx,%rcx
    mov %r9,%rdx
    pop %rsi
    test %rax,%rax
    je .Linsert
    ret
.Linsert:
    .incbin "build/insertcode.bin"
.Lfind:
    .incbin "build/findcode.bin"
.size ht_intern64, .-ht_intern64
.section .note.GNU-stack,"",@progbits
