/* System V AMD64. Arguments are records, count, capacity, heads, tag,
   first ID and second ID. Width checks precede any arena access. */
.text
.p2align 5
.global ht_node
.type ht_node,@function
ht_node:
    cmp $4,%r8
    jae .Lwide
    mov $0x80000000,%eax
    cmp %rax,%r9
    jae .Lwide
    mov 8(%rsp),%r10
    cmp %rax,%r10
    jae .Lwide
    shl $62,%r8
    shl $31,%r9
    add %r8,%r9
    mov %rcx,%r8
    lea (%r9,%r10),%rcx
    .incbin "build/bindcode.bin"
.Lwide:
    xor %eax,%eax
    ret
.size ht_node, .-ht_node
.section .note.GNU-stack,"",@progbits
