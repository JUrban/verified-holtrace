/* Finish a hypothesis set. SysV: nodes, arena, work list, count,
   current word cursor, permanent:cached. A nonzero cache names a
   known enumeration of this set. Return next cursor:handle, or zero.
   Arena offsets are private. Reserve exactly three header words plus
   the number of hypotheses, without alignment padding. */
.text
.p2align 5
.globl ht_bin_finish
.type ht_bin_finish,@function
ht_bin_finish:
    mov %r9d,%eax
    shr $32,%r9
    test %rcx,%rcx
    jz .Lempty
    cmp $1,%rcx
    je .Lone
    test %eax,%eax
    jz .Lallocate
    test %r9,%r9
    jz .Lreturn
    cmp $4194304,%eax
    jae .Lreturn
.Lallocate:
    lea 3(%r8,%rcx),%rax
    mov $4194304,%r10d
    mov $1073741824,%r11d
    test %r9,%r9
    cmovnz %r11,%r10
    cmp %r10,%rax
    ja .Lbad
    lea (%rsi,%r8,4),%rsi
    shl $32,%rax
    or %rax,%r8
    jmp .Lpack
.Lempty:
    xor %eax,%eax
    jmp .Lreturn
.Lone:
    mov (%rdx),%eax
    test %r9,%r9
    jz .Lmark
    cmp $4194304,%eax
    jb .Lbad
.Lmark:
    or $0x80000000,%eax
.Lreturn:
    shl $32,%r8
    or %r8,%rax
    ret
.Lbad:
    xor %eax,%eax
    ret
.Lpack:
    .incbin "build/bin_pack.bin"
.size ht_bin_finish,.-ht_bin_finish
.section .note.GNU-stack,"",@progbits
