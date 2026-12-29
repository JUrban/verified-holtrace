/* Experimental projection leaf. Only call in the qualified typed context.
   RCX = RBX + 1 is the named ID, R9 the term records, RDI the projection.
   The first octet of the name is 'v' (user) or 'c' (opaque constant).
   The result in EDX is the leaf's variable-only mask. */
.intel_syntax noprefix
#ifndef HT_LEAF_INLINE
.text
.global ht_variable_leaf
.type ht_variable_leaf,@function
ht_variable_leaf:
#else
.Luser_mask:
#endif
    mov rax,rbx
    shl rax,4
    mov rax,[r9+rax]
    shr rax,31
    shl rax,4
    mov r10,[rdi-216]
    xor edx,edx
    cmp byte ptr [r10+rax-16],99
    je .Lconstant_mask
    bts edx,ecx
.Lconstant_mask:
    ret
#ifndef HT_LEAF_INLINE
.size ht_variable_leaf,.-ht_variable_leaf
.section .note.GNU-stack,"",@progbits
#endif
