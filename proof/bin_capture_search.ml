(* An exact query is needed only for a binder whose filter overlaps
   the union of active and assigned variables. The value in EAX is the
   current assignment of a different variable. *)
needs "../../proof/bin_capture_frame.ml";;

let ht_cp_search_spec =
 `!pc stack nodes ctx work k m i f v bits live g var.
    ht_cp_space pc stack nodes ctx work /\ live v /\
    ht_seek_ids live g var /\ (!j. live j ==> val j < 134217728)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word(pc+112) /\
          read RSP s = stack /\ read RDI s = nodes /\ read RSI s = ctx /\ read R9 s = work /\
          read R11 s = k /\ read R10 s = m /\ read R8 s = word_zx i /\ read RDX s = f /\
          read RAX s = word_zx v /\ ht_seek_store nodes bits live g var s)
     (\s. read RIP s = word(pc+136) \/
          read RIP s = word(pc+84) /\ read R11 s = k /\ read R10 s = m /\
          read R8 s = word_zx i /\ read RDX s = f /\
          ht_seek_clear (ht_seek_query bits var f (word 0) i) var [] (g v))
     (ht_cp_keep stack work)`;;

let HT_CP_SEARCH = prove
 (ht_cp_search_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_CP_SEEK_SPACE THEN
  MP_TAC (SPEC_ALL HT_CP_CALL) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_CP_CALL_KEEP)) THEN
  FIRST_ASSUM (ASSUME_TAC o SPEC `work:int64` o MATCH_MP HT_ABS_SMALL) THEN
  HT_BIN_HAVE HT_CP_MEMORY THEN
  MP_TAC (SPECL [`pc+145`;`word_sub stack (word 32):int64`;`word(pc+126):int64`;
    `nodes:int64`;`v:int32`;`f:int64`;`word 0:int32`;`i:int32`;`work:int64`;
    `bits:string->ht_plain_type->num`;`live:int32->bool`;`g:int32->ht_plain_tm`;
    `var:string->ht_plain_type->int32`] HT_BIN_SEEK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_cp_saved]) THEN
    ASM_SIMP_TAC[WORD_ZX_0;HT_CP_PARTS];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "answer"))) ASSUME_TAC) THEN
  HT_BIN_HAVE HT_ABS_LARGE THEN HT_BIN_HAVE HT_CP_MEMORY THEN HT_BIN_HAVE HT_CP_SAVED THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`ctx:int64`;`work:int64`;
       `k:int64`;`m:int64`;`i:int32`;`f:int64`;`read RAX w`] HT_CP_BACK) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_seek_frame;C_ARGUMENTS]) THEN
    ASM_SIMP_TAC[WORD_RULE `word_add (word_sub s (word 32)) (word 8):int64 = word_sub s (word 24)`];
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_CP_BACK_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [REMOVE_THEN "answer" STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[WORD_NE_10];
    ASM_REWRITE_TAC[ht_cp_keep] THEN MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN
    EXISTS_TAC `w:x86state` THEN ASM_REWRITE_TAC[]]);;

let HT_CP_CLEAR = prove
 (`!es bits mask live g b var i j f.
    ht_mb_valid es bits mask live g b /\ ht_seek_ids live g var /\
    MEM i (ht_mb_passed b) /\ ~(i = word 0) /\ ht_bin_filter bits (g i) f /\
    ht_seek_clear (ht_seek_query bits var f (word 0) i) var [] (g (ht_mb_map b j))
    ==> ht_mb_other g b i j`,
  REWRITE_TAC[ht_mb_valid;ht_seek_ids;ht_mb_other] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ2_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_BIN_NOT_FREE THEN
  MAP_EVERY EXISTS_TAC [`bits:string->ht_plain_type->num`;`var:string->ht_plain_type->int32`;`f:int64`] THEN
  SUBGOAL_THEN `(var:string->ht_plain_type->int32) x a = i` SUBST1_TAC THENL
   [ASM_MESON_TAC[];ASM_MESON_TAC[]]);;
