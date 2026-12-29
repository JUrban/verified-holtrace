/* Decode a result type followed by exactly two existing term references.
   Inputs: line payload, length, classes, type count, type slots,
   term count, term slots. Success gives RDX = result type, RAX and RCX =
   term references. RDX = all ones signals failure (type IDs are 31-bit). */
.text
.p2align 5
.global ht_args32
.type ht_args32,@function
ht_args32:
    push %r9
    push %rdx
    lea (%rdi,%rsi),%rax
    push %rax
    call .Lpair+46
    pop %rdi
    mov %rdx,%rsi
    pop %rdx
    pop %rcx
    cmp $-1,%rsi
    je .Lreject
    sub %rsi,%rdi
    mov 8(%rsp),%r8
    push %rax
    call .Lpair
    test %rdx,%rdx
    pop %rdx
    jne .Lreject
    ret
.Lreject:
    mov $-1,%rdx
    ret
.Lpair:
    .incbin "build/paircode.bin"
.size ht_args32, .-ht_args32
.section .note.GNU-stack,"",@progbits
