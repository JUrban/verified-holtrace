/* System V AMD64. Resolve one wire reference into the arena.
   As ht_index32 with fifth argument R8 the base of RCX initialized words.
   RDX = UINT64_MAX rejects. Otherwise RAX = referenced value,
   RDX = byte length left. */
.text
.p2align 6
.global ht_fetch32
.type ht_fetch32,@function
ht_fetch32:
    lea (%r8,%rcx,8),%r8
    push %r8
    call .Lindex
    pop %r8
    cmp $-1,%rdx
    je .Ldone
    not %rax
    mov (%r8,%rax,8),%rax
.Ldone:
    ret
.size ht_fetch32, .-ht_fetch32
.Lindex:
    .incbin "build/indexcode.bin"
.section .note.GNU-stack,"",@progbits
