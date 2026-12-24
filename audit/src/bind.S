/* Each bucket packs a 32-bit residue mask above the chain head.
   Physical links count 8-byte words. The return ID counts 16-byte
   records as before. A full table still allows exact hits.

   In the original build the 31 c0 c3 bytes at offset 3 also implement xor %eax,%eax; ret.
   The machine proof checks both decodings of that slice. */
.text
.global ht_bind
.type ht_bind,@function
ht_bind:
#ifdef HT_NEAR_HASH
/* Select a bucket near the higher child ID. For an application
   with IDs a,b, the two 32-bit candidates are 2*a + (b>>30) and
   2*b, so halving the unsigned maximum gives max(a,b).
   Displace it by ten bits from the ordinary hash. */
    mov %rcx,%rax
    shr $30,%rax
    lea (%rcx,%rcx),%r9d
    cmp %r9d,%eax
    cmovb %r9d,%eax
    shr %eax
    imul $0x61c3c031,%rcx,%r9
    shr $36,%r9
    and $1023,%r9d
    add %r9d,%eax
    and $0xfffffff,%eax
#else
    imul $0x61c3c031,%rcx,%rax
    shr $36,%rax
#endif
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
#ifdef HT_NEAR_HASH
    jae .Lexhausted
#else
    jae ht_bind+3
#endif
    lea (%rsi,%rsi),%edx
    mov %rcx,(%rdi,%rdx,8)
    mov %rax,8(%rdi,%rdx,8)
    lea 2(%rdx),%eax
    mov %r9d,4(%r8)
    mov %eax,(%r8)
.Lret:
    shr %eax
    ret
#ifdef HT_NEAR_HASH
.Lexhausted:
    xor %eax,%eax
    ret
#endif
.size ht_bind,.-ht_bind
.section .note.GNU-stack,"",@progbits
