/* Each bucket packs a 32-bit residue mask above the chain head.
   Physical links count 8-byte words. The return ID counts 16-byte
   records as before. A full table still allows exact hits.

   The 31 c0 c3 bytes at offset 3 also implement xor %eax,%eax; ret.
   The machine proof checks both decodings of that slice. */
.text
.global ht_bind
.type ht_bind,@function
ht_bind:
    imul $0x61c3c031,%rcx,%rax
    shr $36,%rax
    and %edx,%eax
    lea (%r8,%rax,8),%r8
    mov 4(%r8),%r9d
    bts %ecx,%r9d
    mov (%r8),%eax
    jnc .Lmiss
.Lwalk:
    cmp -16(%rdi,%rax,8),%rcx
    je .Lret
    mov -8(%rdi,%rax,8),%eax
    test %eax,%eax
    jne .Lwalk
    mov (%r8),%eax
.Lmiss:
    cmp %edx,%esi
    jae ht_bind+3
    lea (%rsi,%rsi),%edx
    mov %rcx,(%rdi,%rdx,8)
    mov %rax,8(%rdi,%rdx,8)
    lea 2(%rdx),%eax
    mov %r9d,4(%r8)
    mov %eax,(%r8)
.Lret:
    shr %eax
    ret
.size ht_bind,.-ht_bind
.section .note.GNU-stack,"",@progbits
