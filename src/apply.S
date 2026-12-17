/* Type check and intern a combination. Inputs: type arena, function and
   argument references, result type, term arena, count, capacity, heads. */
.text
.p2align 5
.global ht_apply
.type ht_apply,@function
ht_apply:
    mov %r8,%r10
    mov %r9,%r11
    call .Lapp
    test %rax,%rax
    je .Lreject
    mov %rax,%rcx
    mov %r10,%rdi
    mov %r11,%rsi
    mov 8(%rsp),%rdx
    mov 16(%rsp),%r8
    .incbin "build/bindcode.bin"
.Lreject:
    ret
.Lapp:
    .incbin "build/appcode.bin"
.size ht_apply, .-ht_apply
.section .note.GNU-stack,"",@progbits
