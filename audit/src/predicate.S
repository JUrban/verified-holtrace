/* Type records, type ID, domain ID. Check that the first type is
   a function from the supplied domain to Bool. */
.text
.global ht_predicate
.type ht_predicate,@function
ht_predicate:
    call .Lunfun
    cmp %rdx,%rax
    jne .Lbad
    lea -2(%rcx,%rcx),%rax
    cmpq $0,(%rdi,%rax,8)
    jne .Lbad
    mov $1,%eax
    ret
.Lbad:
    xor %eax,%eax
    ret
.Lunfun:
    .incbin "build/unfuncode.bin"
.size ht_predicate, .-ht_predicate
.section .note.GNU-stack,"",@progbits
