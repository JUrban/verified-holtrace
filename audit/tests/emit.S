/* Pass System V argument six in RAX, the internal result register. */
.text
.global emit_test
.type emit_test,@function
emit_test:
    mov %r9,%rax
    jmp ht_emit@PLT
.size emit_test, .-emit_test
.section .note.GNU-stack,"",@progbits
