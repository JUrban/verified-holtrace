/* Type constructor declaration. RDI, RSI and RDX specify the input
   and character classes. Stack arguments as ht_tyvar. Return type ID
   in RAX, new distinct count in RDX. Zero RAX rejects. */
.text
.global ht_constructor
.type ht_constructor,@function
ht_constructor:
    mov 8(%rsp),%rcx
    mov 56(%rsp),%r8
    call .Ltycon
    cmp $-1,%rax
    je .Lreject
    mov %rax,%rcx
    mov 24(%rsp),%rdi
    mov 32(%rsp),%rsi
    mov 40(%rsp),%rdx
    mov 48(%rsp),%r8
    mov 56(%rsp),%r9
    .incbin "build/publishcode.bin"
.Lreject:
    xor %eax,%eax
    ret
.Ltycon:
    .incbin "build/tyconcode.bin"
.size ht_constructor, .-ht_constructor
.section .note.GNU-stack,"",@progbits
