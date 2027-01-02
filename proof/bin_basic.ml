(* The complete call from the opcode and operand through the last
   store. The theorem requires no supplied derivation of the new fact. *)
needs "../../proof/bin_basic_prepare.ml";;

let ht_br_writes = new_definition
 `ht_br_writes stack kt z = APPEND [(word_sub stack (word 8):int64,8)] [(ht_bin_slot kt z 0,16)]`;;

let ht_br_result = new_definition
 `ht_br_result axs es db live g sets m q ar kt t <=>
    read RAX t = word 0 \/ read RAX t = word 1 /\
      ?l r ids. ht_pub_ok axs es db live g sets l r ids m q ar kt t`;;

let ht_br_finish_call =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_br_result;ht_br_writes] THEN
  TRY(CONJ_TAC THENL [TRY DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`l:int32`;`r:int32`;`ids:int32 list`] THEN ASM_REWRITE_TAC[];ALL_TAC]) THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_APPEND;;

let HT_BIN_BASIC = prove
 (`!pc stack ra nodes nt kt (kind:int32) (i:int32) (n:int32) (p:int32) z ar
    axs es db sets bits table limit leaf g m q.
    ht_br_space pc stack nodes nt kt /\ ht_bin_leaves leaf /\ ht_dc_eqleaf leaf /\
    table(word 0) = HBoolT /\ ht_fast_history axs es db /\
    val z = (if ar = word 0 then m else q) /\
    nonoverlapping (word(pc+178),LENGTH ht_bin_publish_mc) (ht_bin_slot kt z 0,16) /\
    nonoverlapping (stack,8) (ht_bin_slot kt z 0,16)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_basic_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;kt;word_join kind i;word_join p n;word_join ar z] s /\
          ht_bin_graph es bits table limit leaf (val n) (val p) g (ht_bin_rows nodes nt s) /\
          ht_bt_archive db (ht_bin_live 1 (val n) (val p)) g sets m q (ht_bt_rows kt s))
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          ht_br_result axs es db (ht_bin_live 1 (val n) (val p)) g sets m q ar kt t)
     (ht_bin_preserve (ht_br_writes stack kt z))`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_br_in @ ht_br_theory) HT_BR_PREPARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ready") ASSUME_TAC) THEN
  HT_BIN_HAVE HT_BR_RETURN THEN ht_mt_reg `ht_br_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_br_space;ALLPAIRS]) THEN
  HT_BIN_HAVE HT_BT_FRAME THEN
  REMOVE_THEN "ready" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_br_ready]) THENL
   [HT_BIN_CHAIN_TAC(SPEC_ALL HT_BR_FAIL) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN ht_br_keep HT_BR_FAIL_KEEP THEN ht_br_finish_call THEN
    EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`kt:int64`;`ar:int32`;`z:int32`;
    `word_zx (l:int32):int64`;`word_zx (r:int32):int64`;`word_zx (h:int32):int64`] HT_BR_OUT) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN ht_br_keep HT_BR_OUT_KEEP THEN
  SUBGOAL_THEN `ht_bin_preserve [(word_sub stack (word 8),8)] s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_BIN_HAVE HT_BR_RETURN THEN HT_BIN_HAVE HT_BT_FRAME THEN
  MP_TAC(SPECL [`pc+178`;`stack:int64`;`ra:int64`;`kt:int64`;`z:int32`;`ar:int32`;
    `l:int32`;`r:int32`;`h:int32`;`axs:ht_plain_tm->bool`;`es:ht_plain_entry list`;
    `db:(ht_view_tm->bool)->ht_view_tm->bool`;`ht_bin_live 1 (val(n:int32)) (val(p:int32))`;
    `g:int32->ht_plain_tm`;`sets:int32->int32 list->bool`;`ids:int32 list`;`m:num`;`q:num`]
     HT_BIN_PUBLISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_SIMP_TAC[HT_BR_PARTS];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_br_finish_call THEN
  EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[]);;
