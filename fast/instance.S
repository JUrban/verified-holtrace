/* Run the instance builder to completion. Arguments as in build.S,
   except the word below the work area is the general walk path.
   Keep the suspended target on the stack, away from both traversals. */
.text
.p2align 5
.globl ht_bin_instance
.type ht_bin_instance,@function
ht_bin_instance:
    sub $8, %rsp
    push %rdi
    push %rsi
    push %rdx
    push %r8
    push %r9
.Lbuildcall:
    call .Lbuild
    mov %rax, %rcx
    shr $32, %rcx
    jz .Ldone
    mov %eax, %r8d
    mov %r8, 40(%rsp)
    mov 32(%rsp), %rdi
    mov 24(%rsp), %rsi
    mov 16(%rsp), %rdx
    mov (%rsp), %r9
    mov -8(%r9), %r9
    call .Lwalk
    test %rax, %rax
    jz .Ldone
    mov 40(%rsp), %rcx
    or $0x80000000, %ecx
    mov 32(%rsp), %rdi
    mov 24(%rsp), %rsi
    mov 16(%rsp), %rdx
    mov 8(%rsp), %r8
    mov (%rsp), %r9
    jmp .Lbuildcall
.Ldone:
    add $48, %rsp
    ret
.size ht_bin_instance,.-ht_bin_instance
.Lbuild:
    .incbin "build/bin_build.bin"
.Lwalk:
    .incbin "build/bin_walk.bin"
.section .note.GNU-stack,"",@progbits
