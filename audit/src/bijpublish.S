/* Validate the singleton claim against the installed A/D row.
   Keep the physical slot for publication after the predicate check. */
.text
.global ht_bijpublish
.type ht_bijpublish,@function
ht_bijpublish:
    push %rax
    call .Lselect
    pop %r14
    test %rax,%rax
    jne .Lpublish
    ret
.Lpublish:
    .incbin "build/fact.bin"
.Lselect:
    .incbin "build/bijselect.bin"
.size ht_bijpublish,.-ht_bijpublish
.section .note.GNU-stack,"",@progbits
