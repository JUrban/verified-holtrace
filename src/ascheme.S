/* RBX context, RAX stamp, R11 parameter spine, R14 marker, R15
   representation type. Return RAX representation scheme, R15
   abstraction scheme, R14 introduced type, R11 stamp. */
.text
.global ht_ascheme
.type ht_ascheme,@function
ht_ascheme:
    mov %rax,%rcx
    mov %r11,%rax
    mov %rcx,%r11
    call .Lfun
    test %rax,%rax
    je .Lreject
    mov %r14,%rcx
    call .Lfun
    test %rax,%rax
    je .Lreject
    mov %rax,%r14
    mov %r15,%rcx
    call .Lfun
    test %rax,%rax
    je .Lreject
    mov %rax,%rcx
    mov %r15,%rax
    mov %rcx,%r15
    mov %r14,%rcx
    call .Lfun
.Lreject:
    ret
.Lfun:
    .incbin "build/tyfun.bin"
.size ht_ascheme, .-ht_ascheme
.section .note.GNU-stack,"",@progbits
