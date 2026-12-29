/* R9..R11 and R10..R14 are the two hypothesis ranges. The cells
   at their exclusive ends contain the conclusions. */
.text
.global ht_sclaim
.type ht_sclaim,@function
ht_sclaim:
    xor %ebp,%ebp
    cmp %r11,%r9
    jne .Lnonempty
    cmp %r14,%r10
    jne .Lbad
    jmp .Lcompare
.Lnonempty:
    push %r9
    mov %r10,%r15
    mov %r11,%r9
    mov %r14,%r10
    call .Lcompare
    pop %r9
    test %rax,%rax
    jz .Lbad
    push %r9
    call .Lcover
    pop %r10
    test %rax,%rax
    jz .Lbad
    mov %r15,%r9
    mov %r10,%r15
    mov %r11,%rax
    mov %r14,%r11
    mov %rax,%r14
    mov $1,%ebp
    jmp .Lcover
.Lbad:
    xor %eax,%eax
    ret
.Lcover:
    .incbin "build/rawscover.bin"
.set .Lcompare, .Lcover + 44
.size ht_sclaim, .-ht_sclaim
.section .note.GNU-stack,"",@progbits
