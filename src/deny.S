/* Unsupported inference. Do not publish the staged claim. */
.text
.global ht_deny
.type ht_deny,@function
ht_deny:
    xor %eax,%eax
    ret
.size ht_deny, .-ht_deny
.section .note.GNU-stack,"",@progbits
