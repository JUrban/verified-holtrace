/* Union into the hypothesis work list. SysV: work, used, input,
   length, single ID. A zero length selects the single-ID entry.
   Every call adds at least one candidate, so a return of zero can
   signal a full list without losing a successful empty result. */
.text
.p2align 5
.globl ht_bin_collect
.type ht_bin_collect,@function
ht_bin_collect:
    mov %rsi,%rax
    test %rcx,%rcx
    jz .Lvisit
.Lload:
    mov (%rdx),%r8d
    add $4,%rdx
    dec %rcx
.Lvisit:
    mov %rax,%r9
    test %r9,%r9
    jz .Ladd
.Lscan:
    dec %r9
    cmp %r8d,(%rdi,%r9,4)
    je .Lnext
    test %r9,%r9
    jne .Lscan
.Ladd:
    cmp $65536,%rax
    jae .Lbad
    mov %r8d,(%rdi,%rax,4)
    inc %rax
.Lnext:
    test %rcx,%rcx
    jne .Lload
    ret
.Lbad:
    xor %eax,%eax
    ret
.size ht_bin_collect,.-ht_bin_collect
.section .note.GNU-stack,"",@progbits
