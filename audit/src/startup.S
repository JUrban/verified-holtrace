/* The compact call begins immediately after the two byte tables and
   "ind". Consume the three caller-supplied pointers before any writes. */
.text
.global ht_startup
.type ht_startup,@function
ht_startup:
.Lstart:
    mov 32(%rdx),%rcx
    mov 56(%rdx),%r8
    mov 456(%rdx),%r9
    lea .Lstart-515(%rip),%rax
    mov %rax,144(%rdx)
    lea 512(%rax),%rax
    mov %rax,(%r9)
    movq $3,8(%r9)
    movq $0,16(%r9)
    movq $0,(%rcx)
    movq $0,8(%rcx)
    mov $1,%rax
    mov %rax,24(%r9)
    mov %rax,464(%rdx)
    mov %rax,16(%rcx)
    mov $2,%eax
    mov %rax,472(%rdx)
    mov %rax,24(%rcx)
    mov %rax,40(%rdx)
    movabs $0x300000004,%rax
    mov %rax,(%r8)
.size ht_startup, .-ht_startup
.section .note.GNU-stack,"",@progbits
