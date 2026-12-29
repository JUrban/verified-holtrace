(* The D equation is P r = (rep (abs r) = r). The pointer to
   the name "r" is relative to the verified code. *)
needs "../../proof/bijclaim_pred.ml";;

let HT_BJ_NAMES = prove
 (`ht_symbol (MAP val [word 97:byte]) = SOME "a" /\
   ht_symbol (MAP val [word 114:byte]) = SOME "r"`,
  REWRITE_TAC[HT_SYMBOL;ht_text;ht_ascii;MAP;NOT_CONS_NIL;VAL_WORD;DIMINDEX_8;CONS_11] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HT_BJ_SAVED_KEEP = prove
 (`!ctx nodes q pred s t. ht_bj_saved ctx nodes q pred s /\ read memory t = read memory s ==>
      ht_bj_saved ctx nodes q pred t`,
  REWRITE_TAC[ht_bj_saved;ht_bj_tm;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]);;

let HT_BJ_NODE = prove
 (`!nb tb mb names types nodes s id x y.
    ht_goal_graph nb tb mb names types nodes s /\ nodes (val(id:int64)) x /\ nodes (val id) y ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ht_codes] o
    MATCH_MP HT_VIEW_CODES) THEN ASM_MESON_TAC[]);;

let ht_bj_rep_spec =
 `!pc stack ra ctx nb tb mb names types nodes q rs a b atype rtype pred packed tm.
    nodes (val(word_ushr packed 32)) tm ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijclaim_mc /\
          ht_bc_site ((pc+236)+132) stack ra ctx nb tb mb names types nodes
            (word_add q (word 32)) q rs b a (Fun atype rtype) (Fun rtype atype)
            (word(pc+235)) [word 114] s /\
          read RIP s = word(pc+25) /\ read RSP s = stack /\ read R14 s = q /\
          read RBX s = ctx /\ read RAX s = packed /\ read RDX s = mb /\ ht_bj_saved ctx nodes q pred s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            tm = (Comb pred (Var (ht_user "r") rtype) ===
                  ht_bw_law b a (Fun atype rtype) (Fun rtype atype) "r")))
     (ht_bc_frame stack)`;;

let ht_bj_law_args rep =
  [`pc+236`,`pc:num`;
   (if rep then `word_add q (word 32):int64` else `q:int64`),`q:int64`;
   (if rep then `q:int64` else `word_add q (word 32):int64`),`w:int64`;
   (if rep then `b:string` else `a:string`),`f:string`;
   (if rep then `a:string` else `b:string`),`g:string`;
   (if rep then `Fun atype rtype` else `Fun rtype atype`),`ft:type`;
   (if rep then `Fun rtype atype` else `Fun atype rtype`),`gt:type`;
   (if rep then `word(pc+235):int64` else `word(pc+234):int64`),`p:int64`;
   (if rep then `[word 114:byte]` else `[word 97:byte]`),`xs:byte list`;
   (if rep then `"r"` else `"a"`),`var:string`];;

let ht_bj_site rep st =
  let sub = ht_bj_law_args rep @ [st,`s:x86state`] in
  SUBGOAL_THEN (vsubst sub
    `ht_bc_site (pc+132) stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s`)
    ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BW_SITE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_dh_post;ht_claim_regs];
    ALL_TAC];;

let ht_bj_join st =
  MATCH_MP_TAC HT_BC_TRANS THEN EXISTS_TAC st THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BC_RO THEN ASM_REWRITE_TAC[ht_dh_post;ht_claim_regs];;

let HT_BJ_REP = prove
 (ht_bj_rep_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BW_VIEW) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BJ_EQ) THEN
  MP_TAC(REWRITE_RULE[GSYM ADD_ASSOC;ARITH_RULE `25+119=144`]
    (INST [`pc+25`,`pc:num`;`tm:term`,`p:term`] (SPEC_ALL HT_EQUATION_NODE))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_EQ_HOLD)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_bw_ro;ALL_TAC] THEN
  MP_TAC(INST [`read R8 t`,`i:int64`;`read R9 t`,`j:int64`] (SPEC_ALL HT_BJ_PREPARE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem THEN
    CONJ_TAC THENL [MATCH_MP_TAC HT_BJ_SAVED_KEEP;MATCH_MP_TAC HT_GOAL_GRAPH_MEMORY] THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs])) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_bw_ro;ALL_TAC] THEN
  ht_bj_site true `u:x86state` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BJ_LAW) THEN
  MP_TAC(INST (ht_bj_law_args true @
      [`r:term`,`tm:term`;`read RAX u`,`packed:int64`;`read RCX u`,`refid:int64`])
      (SPEC_ALL HT_BIJLAW_MACHINE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[HT_BJ_NAMES;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_bc_frame stack s v` ASSUME_TAC THENL [ht_bj_join `u:x86state`;ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN SUBGOAL_THEN `x = Var (ht_user "r") rtype` SUBST1_TAC THENL
   [MATCH_MP_TAC (INST [`read RCX u`,`id:int64`;`Var (ht_user "r") rtype`,`y:term`] (SPEC_ALL HT_BJ_NODE)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[codomain]) THEN ASM_SIMP_TAC[];REFL_TAC]);;
