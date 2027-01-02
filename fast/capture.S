/* Discharge one assignment book after all inferences of a LEM step.
   RDI nodes, RSI book, RDX free-variable search workspace.
   R11 counts remaining binders, R10 remaining assignments for R8.
   Walk both arrays backwards, in the order of the logical lists. */
.text
.p2align 5
.globl ht_bin_capture
.type ht_bin_capture,@function
ht_bin_capture:
    mov (%rsi), %rax
    or 8(%rsi), %rax
    test %rax, 16(%rsi)
    jz .Lok
    mov %rdx, %r9
    mov 32(%rsi), %r11d
.Louter:
    test %r11, %r11
    jz .Lok
    dec %r11
    mov 64(%rsi,%r11,4), %r8d
    mov %r8d, %eax
    shl $4, %rax
    mov 8(%rdi,%rax), %rdx
    mov (%rsi), %rax
    or 8(%rsi), %rax
    test %rdx, %rax
    jz .Louter
    mov 24(%rsi), %eax
    cmp %eax, 327744(%rsi,%r8,8)
    jne .Lothers
    cmp %r8d, 327748(%rsi,%r8,8)
    jne .Lbad
.Lothers:
    mov 28(%rsi), %r10d
.Linner:
    test %r10, %r10
    jz .Louter
    dec %r10
    mov 65600(%rsi,%r10,4), %eax
    cmp %r8d, %eax
    je .Linner
    mov 327748(%rsi,%rax,8), %eax
    push %rsi
    push %r11
    push %r10
    mov %eax, %esi
    xor %ecx, %ecx
    call .Lseek
    pop %r10
    pop %r11
    pop %rsi
    test %rax, %rax
    jz .Linner
.Lbad:
    xor %eax, %eax
    ret
.Lok:
    mov $1, %eax
    ret
.size ht_bin_capture,.-ht_bin_capture
.Lseek:
    .incbin "build/bin_seek.bin"
.section .note.GNU-stack,"",@progbits
