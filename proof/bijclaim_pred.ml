(* The D claim refers to the actual predicate of the earlier
   declaration, via a stable physical slot. *)
needs "../../proof/bijclaim_code.ml";;

let ht_bj_tm = new_definition
 `ht_bj_tm ctx i s =
    read (memory :> bytes64
      (word_add (read (memory :> bytes64 (word_add ctx (word 120))) s) (word(8*i)))) s`;;

let ht_bj_saved = new_definition
 `ht_bj_saved ctx nodes q pred s <=>
    nodes (val(word_ushr (ht_bj_tm ctx
          (val(read (memory :> bytes64 (word_add q (word 16))) s)) s) 32)) pred`;;

let HT_BJ_REPACK = prove
 (`!nb tb mb names types nodes s tm j:int64.
    ht_goal_graph nb tb mb names types nodes s /\ nodes (val j) tm ==>
    nodes (val(word_ushr (word_shl j 32) 32)) tm`,
  REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(j:int64) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP 32 * val(j:int64) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD_USHR;VAL_WORD_SHL;DIMINDEX_64;MOD_LT;DIV_MULT;EXP_EQ_0;ARITH_RULE `~(2=0)`]]);;

let HT_BJ_LEFT = prove
 (`!nb tb mb names types nodes s l i key packed pred.
    ht_goal_graph nb tb mb names types nodes s /\ nodes (val i) l /\
    read (memory :> bytes64 (ht_key_addr mb i)) s = key /\
    word_ushr key 62 = word 2 /\ ht_hi31 key = word_ushr packed 32 /\
    nodes (val(word_ushr packed 32)) pred ==>
    ?x. l = Comb pred x /\ nodes (val(ht_lo31 key)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`l:term`,`t:term`;`i:int64`,`id:int64`;`key:int64`,`k:int64`]
    (SPEC_ALL HT_VIEW_KEY)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (fun h ->
    FIRST_ASSUM (X_CHOOSE_THEN `f:term` (X_CHOOSE_THEN `x:term` STRIP_ASSUME_TAC) o
      MATCH_MP HT_KEY_APP o CONJ h))] THEN
  EXISTS_TAC `x:term` THEN ASM_REWRITE_TAC[term_INJ] THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ht_codes] o MATCH_MP HT_VIEW_CODES) THEN
  ASM_MESON_TAC[]);;

let ht_bj_prepare_spec =
 `!pc stack ra ctx nb tb mb names types nodes q pred i j l r.
    nodes (val i) l /\ nodes (val j) r ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijclaim_mc /\ read RIP s = word(pc+144) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read R14 s = q /\ read RDX s = mb /\ read R8 s = i /\ read R9 s = j /\
          ht_bj_saved ctx nodes q pred s /\ ht_goal_graph nb tb mb names types nodes s)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc+236) /\ read RSP s = stack /\ read RDX s = mb /\
          read R14 s = word_add q (word 32) /\ read R15 s = q /\ read R11 s = word(pc+235) /\
          nodes (val(word_ushr (read RAX s) 32)) r /\ ~(read RCX s = word 0) /\
          ?x. l = Comb pred x /\ nodes (val(read RCX s)) x)
     ht_dh_post`;;

let HT_BJ_PREPARE = prove
 (ht_bj_prepare_spec,
  REWRITE_TAC[ensures;ht_bj_saved;ht_dh_post] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BJ_CODE) THEN
  let slot = `read (memory :> bytes64 (word_add q (word 16))) s`
  and packed = `ht_bj_tm ctx (val(read (memory :> bytes64 (word_add q (word 16))) s)) s`
  and key = `read (memory :> bytes64 (ht_key_addr mb i)) s` in
  HT_CHAIN_TAC(INST [slot,`slot:int64`;packed,`pred:int64`;key,`key:int64`;
    `read (memory :> bytes64 (word_add ctx (word 120))) s`,`slots:int64`] (SPEC_ALL HT_BJ_PRED)) THENL
   [ASM_REWRITE_TAC[ht_bj_tm];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post] o MATCH_MP HT_BJ_PRED_KEEP)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC (INST [`r:term`,`tm:term`] (SPEC_ALL HT_BJ_REPACK));
    MATCH_MP_TAC (INST [key,`key:int64`;packed,`packed:int64`] (SPEC_ALL HT_BJ_LEFT))] THEN
  ASM_REWRITE_TAC[]);;
