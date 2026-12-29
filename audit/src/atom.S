/* Publish a validated term key with its resolved type. Arguments:
   term dictionary, distinct count, capacity, key, heads, type ID,
   term slots, slot count, slot capacity. Preserve R11 for the parent.
   Return distinct term count, or zero. */
.text
.global ht_atom
.type ht_atom,@function
ht_atom:
    mov 16(%rsp),%rax
    cmp 24(%rsp),%rax
    jae .Lbad
    push %r9
    call .Lbind
    pop %rdx
    mov %rsi,%r8
    mov 8(%rsp),%rdi
    mov 16(%rsp),%rsi
    mov 24(%rsp),%rcx
    .incbin "build/emitcode.bin"
.Lbad:
    xor %eax,%eax
    ret
.Lbind:
    .incbin "build/bindcode.bin"
.size ht_atom, .-ht_atom
.section .note.GNU-stack,"",@progbits
