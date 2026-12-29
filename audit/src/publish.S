/* Publish one canonical ID in declaration order. Args: records, used,
   capacity, validated key, heads, slots, slot length, slot capacity.
   Return ID (zero on failure) and the distinct count on success. */
.text
.p2align 5
.global ht_publish
.type ht_publish,@function
ht_publish:
    mov 8(%rsp),%rax
    cmp 16(%rsp),%rax
    jae .Lfull
    push %r9
    call .Lbind
    pop %r9
    mov %rsi,%rdx
    test %rax,%rax
    je .Lexit
    mov 8(%rsp),%r10
    mov %rax,(%r9,%r10,8)
    cmp %rax,%rdx
    cmovb %rax,%rdx
.Lexit:
    ret
.Lfull:
    xor %eax,%eax
    ret
.Lbind:
    .incbin "build/bindcode.bin"
.size ht_publish, .-ht_publish
.section .note.GNU-stack,"",@progbits
