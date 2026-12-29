/* Pure c payload: type reference followed by exactly '=' or '@'.
   First five arguments as ht_fetch32. Stack holds term slots, used,
   limit, term records, distinct count, capacity, heads, type records. */
.text
.global ht_constant
.type ht_constant,@function
ht_constant:
    lea (%rdi,%rsi),%r9
    push %r9
    call .Lfetch
    pop %rdi
    cmp $1,%rdx
    jne .Lreject
    movzbq -1(%rdi),%rdx
    cmp $61,%rdx
    je .Lequal
    cmp $64,%rdx
    jne .Lreject
    mov $1,%edx
    jmp .Lboth
.Lequal:
    xor %edx,%edx
.Lboth:
    mov %rax,%rsi
    mov 64(%rsp),%rdi
    push %rax
    call .Lprimitive
    pop %r9
    test %rax,%rax
    je .Lreject
    mov %rax,%rcx
    mov 32(%rsp),%rdi
    mov 40(%rsp),%rsi
    mov 48(%rsp),%rdx
    mov 56(%rsp),%r8
    .incbin "build/atomcode.bin"
.Lreject:
    xor %eax,%eax
    ret
.Lfetch:
    .incbin "build/fetchcode.bin"
.Lprimitive:
    .incbin "build/primitivecode.bin"
.size ht_constant, .-ht_constant
.section .note.GNU-stack,"",@progbits
