(* The same entry checks both inverse laws. The flag selects the
   orientation, variable name and whether to check the predicate. *)
needs "../../proof/bijclaim_rep.ml";;

let ht_bj_ready = new_definition
 `ht_bj_ready pc stack ra ctx nb tb mb names types nodes q rs a b atype rtype pred s <=>
    bytes_loaded s (word pc) ht_bijclaim_mc /\ read RBX s = ctx /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
    ht_bj_saved ctx nodes q pred s /\
    ht_bc_site ((pc+236)+132) stack ra ctx nb tb mb names types nodes
      q (word_add q (word 32)) rs a b (Fun rtype atype) (Fun atype rtype)
      (word(pc+234)) [word 97] s /\
    ht_bc_site ((pc+236)+132) stack ra ctx nb tb mb names types nodes
      (word_add q (word 32)) q rs b a (Fun atype rtype) (Fun rtype atype)
      (word(pc+235)) [word 114] s`;;

let ht_bj_run_spec =
 `!pc stack ra ctx nb tb mb names types nodes q rs a b atype rtype pred packed tm rep.
    nodes (val(word_ushr packed 32)) tm ==>
    ensures x86
     (\s. ht_bj_ready pc stack ra ctx nb tb mb names types nodes q rs a b atype rtype pred s /\
          read RIP s = word pc /\ read RSP s = stack /\ read R14 s = q /\
          read RCX s = (if rep then word 1 else word 0) /\ read RAX s = packed)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            tm = (if rep then
                    Comb pred (Var (ht_user "r") rtype) === ht_bw_law b a (Fun atype rtype) (Fun rtype atype) "r"
                  else ht_bw_law a b (Fun rtype atype) (Fun atype rtype) "a")))
     (ht_bc_frame stack)`;;

let HT_BJ_RUN = prove
 (ht_bj_run_spec,
  REWRITE_TAC[ensures;ht_bj_ready] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BJ_CODE) THEN
  HT_CHAIN_TAC(SPEC_ALL HT_BJ_OPEN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs] o MATCH_MP HT_BJ_OPEN_KEEP)) THEN
  ASM_CASES_TAC `rep:bool` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ht_bj_site true `t:x86state` THEN
    MP_TAC(SPEC_ALL HT_BJ_REP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
     [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem THEN
      MATCH_MP_TAC HT_BJ_SAVED_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC];
    ht_bj_site false `t:x86state` THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BJ_LAW) THEN
    MP_TAC(INST (ht_bj_law_args false @ [`word 0:int64`,`refid:int64`]) (SPEC_ALL HT_BIJLAW_MACHINE)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[HT_BJ_NAMES;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;DISCH_THEN HT_CHAIN_TAC] THENL
     [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;ALL_TAC]] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN ht_bj_join `t:x86state`);;

let HT_BJ_LAWS = prove
 (`!k a b vs pred. ht_bijections k a b vs pred =
    let atype = ht_tyapp k (MAP Tyvar vs) in
    let rtype = domain (typeof pred) in
     (ht_bw_law a b (Fun rtype atype) (Fun atype rtype) "a",
      Comb pred (Var (ht_user "r") rtype) === ht_bw_law b a (Fun atype rtype) (Fun rtype atype) "r")`,
  REWRITE_TAC[ht_bijections;ht_bw_law;LET_DEF;LET_END_DEF;codomain]);;
