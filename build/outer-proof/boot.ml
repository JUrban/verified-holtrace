(* The prologue needs no preloaded logical state. Its declaration tables
   have zero counts and empty buckets. The inference state remains a parameter. *)
needs "../outer-proof/remainder.ml";;

let ht_blank = new_definition
 `ht_blank (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) classes s <=>
    ht_name_fields ctx nb nc nh 0 s /\
    ht_type_fields ctx tybase tc th tb tymax 0 0 s /\
    ht_term_fields ctx base cap heads mb slots 0 0 s /\
    ht_clear_heads nh s /\ ht_clear_heads th s /\ ht_clear_heads heads s /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = classes`;;

let ht_boot = new_definition
 `ht_boot a bs layout pc stack classes <=>
    ht_drive_storage a bs pc stack /\
    ht_place layout pc (word_sub stack (word 24)) classes /\
    ht_cursor layout (word_sub stack (word 24)) a bs /\
    nonoverlapping (word_sub stack (word 32),32) (word(pc+229),LENGTH ht_dispatch_mc) /\
    nonoverlapping (word_sub stack (word 32),32) (classes,512)`;;

let HT_BLANK = prove
 (`!layout classes s. ht_blank layout classes s ==>
     ht_decls layout [] [] s /\
     read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_blank;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_DECLS_EMPTY THEN ASM_REWRITE_TAC[]);;

let HT_INIT_AREAS = prove
 (`!layout pc stack classes.
    ht_place layout pc (word_sub stack (word 24)) classes ==>
    ALL (nonoverlapping (word_sub stack (word 32),32)) (ht_regions layout)`,
  REWRITE_TAC[ht_place] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th -> MP_TAC (MATCH_MP HT_CURSOR_SUB
    (CONJ th (ARITH_RULE `216 + 32 <= 256`)))) THEN
  REWRITE_TAC[WORD_RULE
    `word_add (word_sub (word_sub s (word 24)) (word 224)) (word 216):int64 = word_sub s (word 32)`]);;

let HT_INIT_READY = prove
 (`!a bs layout pc stack classes s body u.
    ht_boot a bs layout pc stack classes /\
    ht_static pc classes s /\ ht_blank layout classes s /\
    bs = APPEND ht_magic body /\ ht_drive_init_frame stack s u ==>
    ht_cursor layout (word_sub stack (word 24)) (word_add a (word 11)) body /\
    ht_static pc classes u /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) u = classes /\
    ht_decls layout [] [] u`,
  REWRITE_TAC[ht_boot;ht_drive_storage;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_INIT_AREAS) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_INIT_PROTECTED) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BLANK) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
      ACCEPT_TAC (REWRITE_RULE[HT_HEADER_LENGTH] (MATCH_MP HT_CURSOR_PREFIX (CONJ th h)))));
    MATCH_MP_TAC HT_KEEP_STATIC THEN
    MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 32):int64,32)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ASM_MESON_TAC[HT_KEEP_POINTER];ASM_MESON_TAC[HT_KEEP_LAYOUT]]);;

