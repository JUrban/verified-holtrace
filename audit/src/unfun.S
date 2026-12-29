/* Type dictionary and valid one-based ID. If this is a function type,
   return the domain and codomain IDs in RAX, RCX. Otherwise RAX = 0. */
.text
.global ht_unfun
.type ht_unfun,@function
ht_unfun:
    lea -2(%rsi,%rsi),%rax
    mov (%rdi,%rax,8),%rax
    mov %rax,%rcx
    shr $62,%rcx
    cmp $2,%rcx
    jne .Lbad
    mov %rax,%rcx
    and $0x7fffffff,%rcx
    shr $31,%rax
    and $0x7fffffff,%rax
    ret
.Lbad:
    xor %eax,%eax
    ret
.size ht_unfun, .-ht_unfun
.section .note.GNU-stack,"",@progbits
