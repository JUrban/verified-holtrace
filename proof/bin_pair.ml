(* The explicit assignments are hints. Their order, choice of key and
   values need no external interpretation. The subsequent comparisons
   share the resulting typed substitution and enlarged active mask. *)
needs "../../proof/bin_pair_rows.ml";;

let ht_bp_space = new_definition
 `ht_bp_space pc stack nodes ctx <=>
     nonoverlapping (word pc,LENGTH ht_bin_pair_mc) (ctx,1074069568) /\
     nonoverlapping (stack,8) (ctx,1074069568) /\
     nonoverlapping (nodes,2147483648) (ctx,1074069568)`;;

let ht_bp_fx = `read (memory :> bytes64 (ht_bin_slot nodes i 8)) s`;;
let ht_bp_fy = `read (memory :> bytes64 (ht_bin_slot nodes j 8)) s`;;

let HT_BIN_PAIR = prove
 (`!pc stack ra nodes nt ctx i j n p es bits table limit leaf g b mask st.
    ht_bp_space pc stack nodes ctx /\ ht_bin_varleaf leaf /\
    ht_mb_valid es bits mask (ht_bin_live 1 (val n) (val p)) g b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_pair_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;ctx;word_zx (i:int32);word_zx (j:int32);
                       word_join (p:int32) (n:int32)] s /\
          ht_bin_graph es bits table limit leaf (val n) (val p) g (ht_bin_rows nodes nt s) /\
          ht_mm_mem ctx st mask b s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/ read RAX t = word 1 /\
            ?fx fy. ht_mm_mem ctx st (word_or mask fx) (ht_mb_set b i j fy) t /\
                    ht_mb_valid es bits (word_or mask fx) (ht_bin_live 1 (val n) (val p)) g
                       (ht_mb_set b i j fy)))
     (ht_bin_preserve [(ctx,1074069568)])`,
  REWRITE_TAC[ensures;ht_bp_space] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`nodes:int64`;`nt:int64`;
    `ctx:int64`;`i:int32`;`j:int32`;`n:int32`;`p:int32`;
    `read (memory :> bytes32 (ht_bin_slot nodes i 0)) s`;
    `read (memory :> bytes32 (ht_bin_index nt i)) s`;
    `read (memory :> bytes32 (ht_bin_index nt j)) s`;
    `word(LENGTH(ht_mb_bound b)):int32`] HT_BP_TEST) THENL
   [ht_mt_reg `ht_mm_mem` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mm_mem]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "test")
    (ASSUME_TAC o MATCH_MP HT_BP_TEST_KEEP)) THEN
  REMOVE_THEN "test" MP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM STRIP_ASSUME_TAC THEN STRIP_TAC;
    STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[]] THEN
  HT_BIN_HAVE HT_BP_ROWS THEN
  SUBGOAL_THEN `nonoverlapping (ht_bin_slot nodes j 8,8) (ctx,1074069568)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_bin_slot] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`nodes:int64`;`ctx:int64`;
    `i:int32`;`j:int32`;ht_bp_fx;ht_bp_fy;`st:int32`;`mask:int64`;`b:ht_match_book`] HT_BP_UPDATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o MATCH_MP HT_BIN_OUTSIDE) THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_BIN_CODE;MATCH_MP_TAC HT_MM_MEM_KEEP] THEN
    MAP_EVERY EXISTS_TAC [ht_bi_nil;`s:x86state`] THEN ASM_REWRITE_TAC[ALL];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [TRY DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [ht_bp_fx;ht_bp_fy] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BIN_PRESERVE_PRE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;
