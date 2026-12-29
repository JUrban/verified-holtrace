/* Type variable declaration. First six arguments as ht_name.
   Stack: type slot count, slot capacity, type records, distinct type
   count, type capacity, type heads, type slots. Return type ID in RAX,
   new type count in RDX and name count in R11. Zero RAX rejects. */
.text
.p2align 5
.global ht_tyvar
.type ht_tyvar,@function
ht_tyvar:
    call .Lname
    test %rax,%rax
    je .Lreject
    mov %rdx,%r11
    shl $31,%rax
    movabs $0x4000000000000000,%rcx
    add %rax,%rcx
    mov 24(%rsp),%rdi
    mov 32(%rsp),%rsi
    mov 40(%rsp),%rdx
    mov 48(%rsp),%r8
    mov 56(%rsp),%r9
    .incbin "build/publishcode.bin"
.Lreject:
    ret
.Lname:
    .incbin "build/namecode.bin"
.size ht_tyvar, .-ht_tyvar
.section .note.GNU-stack,"",@progbits
