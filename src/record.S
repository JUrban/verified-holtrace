/* One nonempty LF record for dispatch. RAX = opcode or zero on
   failure, RDI/RSI = payload span, RCX/RDX = remaining input. */
.text
.global ht_record32
.type ht_record32,@function
ht_record32:
    mov %rdi,%r8
    call .Lline
    cmp $-1,%rax
    je .Lreject
    test %rax,%rax
    je .Lreject
    mov %rdi,%rcx
    lea 1(%r8),%rdi
    lea -1(%rax),%rsi
    movzbq (%r8),%rax
    ret
.Lreject:
    xor %eax,%eax
    ret
.Lline:
    .incbin "build/linecode.bin"
.size ht_record32, .-ht_record32
.section .note.GNU-stack,"",@progbits
