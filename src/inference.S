/* The internal checker is allowed to use RBP, R14 and R15 as additional
   temporaries. Save them at the System V adapter boundary. */
.text
.global ht_cached
.type ht_cached,@function
ht_cached:
    push %rbp
    push %r14
    push %r15
    call ht_inference
    pop %r15
    pop %r14
    pop %rbp
    ret
.size ht_cached, .-ht_cached

.section .ht_inference,"ax",@progbits
.global ht_inference
.type ht_inference,@function
ht_inference:
#ifdef HT_FLEX
    .incbin "build/rawmanifest.bin"
#endif
#ifdef HT_OPAQUE
    .incbin "build/rawopaquedrive.bin"
#elif defined(HT_EXPORTS_DRIVER)
    .incbin "build/rawexportdrive.bin"
#else
    .incbin "build/rawdrive.bin"
#endif
    .incbin "build/dispatch.bin"
    .incbin "build/rawfixed.bin"
#ifdef HT_NINE
    .incbin "build/rawsub.bin"
#endif
    .incbin "build/rawclaims.bin"
#ifdef HT_EXPECT_DRIVER
    .incbin "build/rawspecified.bin"
#else
    .incbin "build/rawtarget.bin"
#endif
#ifdef HT_EIGHT
    .incbin "build/rawfree.bin"
#endif
    .incbin "build/rawprecache.bin"
#ifdef HT_EIGHT
#ifdef HT_NINE
#ifdef HT_TEN
    .incbin "build/rawguardtypeinst.bin"
    .incbin "build/rawtrule.bin"
#endif
    .incbin "build/rawguardinst.bin"
    .incbin "build/rawsrule.bin"
#endif
    .incbin "build/rawabsrule.bin"
#endif
#ifdef HT_SEVEN
    .incbin "build/rawtransrule.bin"
    .incbin "build/rawmkcombrule.bin"
#endif
    .incbin "build/raweqmp.bin"
    .incbin "build/rawdeduct.bin"
    .incbin "build/rawrefl.bin"
    .incbin "build/rawassume.bin"
    .incbin "build/rawrb.bin"
    .incbin "build/rawdeny.bin"
#ifdef HT_EXPORTS_DRIVER
    .incbin "build/rawexportgate.bin"
    .incbin "build/rawslash.bin"
#endif
#ifdef HT_FLEX
    .incbin "build/rawflexgate.bin"
    .incbin "build/rawflex.bin"
    .incbin "build/rawequation.bin"
    .incbin "build/rawdefhead.bin"
    .incbin "build/rawseal.bin"
#elif defined(HT_OPAQUE)
    .incbin "build/rawopaquegate.bin"
#endif
.size ht_inference, .-ht_inference
.section .note.GNU-stack,"",@progbits
