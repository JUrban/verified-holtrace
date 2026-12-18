/* RAX holds a packed equality, RDX the term table. RCX is zero
   for A or the required argument ID from D's predicate application.
   The inverse-law body takes the other registers unchanged. */
.text
.global ht_bijlaw
.type ht_bijlaw,@function
ht_bijlaw:
    .incbin "build/rawequation.bin"
    test %rcx,%rcx
    je .Lgo
    cmp %r9,%rcx
    je .Lgo
    xor %eax,%eax
    ret
.Lgo:
    .incbin "build/bijcore.bin"
.size ht_bijlaw,.-ht_bijlaw
.section .note.GNU-stack,"",@progbits
