(* The assignment may replace an earlier explicit pair. In particular
   this update does not require the key to be unassigned. *)
needs "../../proof/bin_pair_frame.ml";;

let HT_BP_UPDATE = prove
 (`!pc stack ra nodes ctx i j fx fy st mask b.
    val i < 134217728 /\ ~(j = word 0) /\ LENGTH(ht_mb_bound b) < 65536 /\
    nonoverlapping (word pc,LENGTH ht_bin_pair_mc) (ctx,1074069568) /\
    nonoverlapping (ht_bin_slot nodes j 8,8) (ctx,1074069568) /\
    nonoverlapping (stack,8) (ctx,1074069568)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_pair_mc /\ read RIP s = word(pc+95) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = nodes /\ read RDX s = ctx /\ read RCX s = word_zx i /\
          read R8 s = word_zx j /\ read R10 s = word_shl (word_zx i) 4 /\
          read R11 s = word_zx (word(LENGTH(ht_mb_bound b)):int32) /\
          read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = fx /\
          read (memory :> bytes64 (ht_bin_slot nodes j 8)) s = fy /\
          ht_mm_mem ctx st mask b s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\ read RAX t = word 1 /\
          ht_mm_mem ctx st (word_or mask fx) (ht_mb_set b i j fy) t)
     (ht_bin_preserve [(ctx,1074069568)])`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`nodes:int64`;`ctx:int64`;`i:int32`;`j:int32`;
    `word(LENGTH(ht_mb_bound b)):int32`;`mask:int64`;`fx:int64`] HT_BP_MASK) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ht_mt_reg `ht_mm_mem` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mm_mem]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_BP_MASK_FRAME)) THEN
  HT_BIN_HAVE HT_BP_MEM_MASK THEN HT_BIN_HAVE HT_BP_STABLE THEN
  MP_TAC(SPECL [`pc:num`;`nodes:int64`;`ctx:int64`;`i:int32`;`j:int32`;
    `word(LENGTH(ht_mb_bound b)):int32`;`st:int32`;`fy:int64`;`ht_mb_values b`] HT_BP_SET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HT_MM_LENGTH;LT_IMP_LE];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [MP_TAC (MATCH_MP HT_BIN_OUTSIDE (ASSUME `ht_bin_preserve [(ctx,1074069568)] s u`)) THEN
    REWRITE_TAC[ht_bin_outside;ALL] THEN STRIP_TAC THEN
    ht_mt_reg `ht_mm_mem` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mm_mem]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ctx:int64`;`i:int32`;`LENGTH(ht_mb_bound b)`] HT_BP_SET_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MP_TAC o SPECL [`u:x86state`;`v:x86state`])] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_bin_preserve [(ctx,1074069568)] s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`s:x86state`;`v:x86state`] HT_BP_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_MM_MEM_SET THEN
  HT_BIN_CHAIN_TAC(SPEC_ALL HT_BP_BACK) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BP_BACK_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_MM_MEM_KEEP THEN MAP_EVERY EXISTS_TAC [ht_bi_nil;`v:x86state`] THEN
    ASM_REWRITE_TAC[ALL];
    MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[]]);;
