/* Rules with a node operand and no theorem premise. SysV:
   nodes, node types, theorem rows, opcode:i, p:n, permanent:z.
   R10 and R11 hold the output arguments during equation inspection.
   The only exit on success is through the embedded theorem writer. */
.text
.p2align 5
.globl ht_bin_basic
.type ht_bin_basic,@function
ht_bin_basic:
    mov %r8,%rax
    shr $32,%rax
    test %ecx,%ecx
    jz .Lbad
    cmp $4194304,%ecx
    cmovb %r8d,%eax
    cmp %eax,%ecx
    jae .Lbad
    mov %rdx,%r10
    mov %r9,%r11
    xor %r9d,%r9d
    mov %rcx,%rdx
    shr $32,%rdx
    mov %ecx,%ecx
    cmp $9,%edx
    je .Lrefl
    cmp $10,%edx
    je .Lasm
    cmp $11,%edx
    jne .Lbad
    mov %rcx,%rax
    shl $4,%rax
    mov (%rdi,%rax),%edx
    mov %edx,%esi
    shr $29,%esi
    cmp $3,%esi
    jne .Lbad
    and $134217727,%edx
    shl $4,%rdx
    mov (%rdi,%rdx),%r8d
    mov %r8d,%esi
    shr $29,%esi
    cmp $4,%esi
    jne .Lbad
    and $134217727,%r8d
    cmp 4(%rdi,%rax),%r8d
    jne .Lbad
    mov 4(%rdi,%rdx),%r8d
    jmp .Lcommit
.Lbad:
    xor %eax,%eax
    ret
.Lrefl:
    mov %ecx,%r8d
    jmp .Lcommit
.Lasm:
    cmpl $0,(%rsi,%rcx,4)
    jne .Lbad
    mov %ecx,%r9d
    or $0x80000000,%r9d
    mov %rcx,%rsi
    call .Ldecompose
    mov %eax,%ecx
    mov %rax,%r8
    shr $32,%r8
.Lcommit:
    mov %r10,%rdi
    mov %r11d,%esi
    mov %r11,%rdx
    shr $32,%rdx
.Lpublish:
    .incbin "build/bin_publish.bin"
.Ldecompose:
    .incbin "build/bin_decompose.bin"
.size ht_bin_basic,.-ht_bin_basic
.section .note.GNU-stack,"",@progbits
