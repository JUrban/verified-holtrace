(* The variable case reads only stamped values. Assignments require
   equal type indices. A conflicting value requests a complete retry. *)
needs "../../proof/bin_match_assign.ml";;

let ht_mt_finish =
  FIRST_ASSUM (fun th -> MATCH_MP_TAC th THEN ht_mt_done_tac THEN NO_TAC);;

let ht_mt_failure = HT_BIN_HAVE HT_MT_READ THEN ht_mt_finish;;

let ht_mt_retain = HT_BIN_HAVE HT_MT_HAVE THEN
  ht_mt_reg `ht_mt_have` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mt_have]);;

let HT_MT_CHECK_SET = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b i j tx ty f s goal.
    ht_mt_have K ctx work st mask path b s /\ read RIP s = word(pc+233) /\
    read RCX s = word_zx i /\ read R8 s = word_zx j /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_index nt i)) t = tx) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_index nt j)) t = ty) /\
    (!t. K t ==> read (memory :> bytes64 (ht_bin_slot nodes j 8)) t = f) /\
    val i < 134217728 /\ val j < 134217728 /\ ~(j = word 0) /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    (!t. ht_mt_done pc K ctx work st mask path (ht_mb_set b i j f) t /\ tx = ty
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_mt_unpack THEN
  HT_BIN_CHAIN_TAC (SPECL ([`pc:num`;`nt:int64`;`ctx:int64`] @ ht_mt_ij @
      [`tx:int32`;`ty:int32`;ht_mt_bd;ht_mt_depth]) HT_MATCH_CHECK_SET) THENL
   [ht_mt_fields THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN
  SUBGOAL_THEN `val(word(LENGTH(ht_mb_bound b)):int32) = LENGTH(ht_mb_bound b)` SUBST1_TAC THENL
   [ht_mt_fields THEN ASM_SIMP_TAC[HT_MM_LENGTH];ALL_TAC] THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)) THEN HT_BIN_HAVE HT_MT_HAVE THEN
    ht_mt_apply HT_MT_ASSIGN (ht_mt_data @ ht_mt_ij @ [`f:int64`;`u:x86state`;`goal:x86state->bool`]) THEN
    GEN_TAC THEN DISCH_TAC THEN ht_mt_finish;
    ht_mt_failure]);;

let HT_MT_VAR = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b i j u tx ty f s goal.
    ht_mt_have K ctx work st mask path b s /\ read RIP s = word(pc+193) /\
    read RCX s = word_zx i /\ read R8 s = word_zx j /\ read RAX s = word_zx (u:int32) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_index nt i)) t = tx) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_index nt j)) t = ty) /\
    (!t. K t ==> read (memory :> bytes64 (ht_bin_slot nodes j 8)) t = f) /\
    val i < 134217728 /\ val j < 134217728 /\ ~(j = word 0) /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    (!t. K t /\ ht_mm_mem ctx st mask b t /\ read RIP t = word(pc+227) ==> eventually x86 goal t) /\
    (!t. ht_mt_done pc K ctx work st mask path b t /\ ht_mb_map b i = j
         ==> eventually x86 goal t) /\
    (!t. ht_mt_done pc K ctx work st mask path (ht_mb_set b i j f) t /\
         word_ushr u 29 = word 1 /\ ht_mb_map b i = word 0 /\ tx = ty
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_mt_unpack THEN
  HT_BIN_CHAIN_TAC (SPECL ([`pc:num`;`ctx:int64`] @ ht_mt_ij @ [`u:int32`;`st:int32`;
    `read (memory :> bytes32 (ht_mm_slot ctx i 0)) s`;
    `read (memory :> bytes32 (ht_mm_slot ctx i 4)) s`;ht_mt_depth]) HT_MATCH_VAR) THENL
   [ht_mt_fields THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN
  SUBGOAL_THEN `ht_mm_cell ctx st (ht_mb_map b) i s` MP_TAC THENL
   [ht_mt_fields THEN ASM_SIMP_TAC[];REWRITE_TAC[ht_mm_cell] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `word_ushr (u:int32) 29 = word 1` THEN
  ASM_REWRITE_TAC[] THENL [ALL_TAC;STRIP_TAC THEN ht_mt_failure] THEN
  ASM_CASES_TAC `ht_mb_map b i = word 0` THEN ASM_SIMP_TAC[] THENL
   [STRIP_TAC THEN HT_BIN_HAVE HT_MT_HAVE THEN
    ht_mt_apply HT_MT_CHECK_SET (ht_mt_data @ ht_mt_ij @
      [`tx:int32`;`ty:int32`;`f:int64`;`v:x86state`;`goal:x86state->bool`]) THEN
    GEN_TAC THEN STRIP_TAC THEN ht_mt_finish;
    ASM_CASES_TAC `ht_mb_map b i = j` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ht_mt_retain THENL
     [SUBGOAL_THEN `ht_mt_done pc K ctx work st mask path b v` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[ht_mt_done];ht_mt_finish];
      ht_mt_finish]]);;
