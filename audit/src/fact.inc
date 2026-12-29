/* Publish R14 as the sole term slot in a checked sequent. Capacity
   failures leave both cursors and the pending value unchanged. */
.Lpublish:
    mov HT_NTHMS(%rbx),%rcx
    cmp HT_LIMIT(%rbx),%rcx
    jae .Lbad
    mov HT_ENDS(%rbx),%rdi
    mov (%rdi,%rcx,8),%rdx
    cmp HT_ROOM(%rbx),%rdx
    jae .Lbad
    mov HT_CELLS(%rbx),%rsi
    mov %r14,(%rsi,%rdx,8)
    inc %rdx
    mov %rdx,8(%rdi,%rcx,8)
    inc %rcx
    mov %rcx,HT_NTHMS(%rbx)
    movq $0,HT_FRESH(%rbx)
    mov $1,%eax
    ret
.Lbad:
    xor %eax,%eax
    ret
