(* The companion stores names as input slices. A successful peel
   recovers the actual type ID and a node for the remaining argument. *)
needs "../../proof/bijapp_code.ml";;

let ht_ba_name = new_definition
 `ht_ba_name rs q name s <=>
    ht_bij_text rs name (read (memory :> bytes64 q) s)
        (read (memory :> bytes64 (word_add q (word 8))) s) s`;;

let ht_ba_graph = new_definition
 `ht_ba_graph ctx nb tb mb names types nodes s <=>
    read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
    read (memory :> bytes64 ctx) s = nb /\
    ht_goal_graph nb tb mb names types nodes s`;;

let ht_bijapp_spec =
 `!pc stack ra ctx nb tb mb names types nodes i q rs name tm.
    nodes (val i) tm ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijapp_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read R8 s = i /\ read RSI s = q /\
          ht_ba_graph ctx nb tb mb names types nodes s /\ ht_ba_name rs q name s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ty arg. tm = Comb (Var (ht_const name) ty) arg /\
                     types (val(read RCX s)) ty /\ nodes (val(read R8 s)) arg))
     ht_dh_post`;;

let HT_BIJAPP_MACHINE = prove
 (ht_bijapp_spec,
  REWRITE_TAC[ensures;ht_ba_graph;ht_ba_name;ht_bij_text;HT_SYMBOL;ht_dh_post] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let k = `read (memory :> bytes64 (ht_key_addr mb i)) s`
  and addr = `read (memory :> bytes64 q) s` in
  HT_CHAIN_TAC(INST [k,`x:int64`;addr,`p:int64`;`word(LENGTH(bs:byte list)):int64`,`n:int64`]
      (SPEC_ALL HT_BA_HEAD)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs] o MATCH_MP HT_BA_KEEP)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_dh_pass] THEN
  MP_TAC(INST [k,`k:int64`;`i:int64`,`id:int64`;`tm:term`,`t:term`] (SPEC_ALL HT_VIEW_KEY)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (fun h ->
    FIRST_ASSUM (X_CHOOSE_THEN `f:term` (X_CHOOSE_THEN `arg:term` STRIP_ASSUME_TAC) o
      MATCH_MP HT_KEY_APP o CONJ h))] THEN
  SUBGOAL_THEN `ht_goal_graph nb tb mb names types nodes t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_GOAL_GRAPH_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(INST [`pc+71`,`pc:num`;addr,`p:int64`;`bs:byte list`,`xs:byte list`;
    `HD "c"`,`c:char`;`word 99:int64`,`k:int64`;mk_comb(`ht_hi31`,k),`i:int64`;
    `f:term`,`l:term`;mk_comb(`ht_lo31`,k),`r:int64`] (SPEC_ALL HT_DEFHEAD)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[HD;ht_ascii] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[ht_dh_post;ht_claim_regs] THEN STRIP_TAC THEN
  ht_dh_pass THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`ty:type`;`arg:term`] THEN
  ASM_REWRITE_TAC[ht_const]);;
