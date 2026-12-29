(* The equality decoder supplies the missing type of the variable.
   Both function types come from the installed declaration. *)
needs "../../proof/bijlaw_code.ml";;

let ht_bw_law = new_definition
 `ht_bw_law f g ft gt var =
    let r = Var (ht_user var) (codomain ft) in
    Comb (Var (ht_const f) ft) (Comb (Var (ht_const g) gt) r) === r`;;

let ht_bijlaw_spec =
 `!pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs var packed refid tm.
    nodes (val(word_ushr packed 32)) tm /\
    LENGTH xs = 1 /\ ht_symbol (MAP val (xs:byte list)) = SOME var ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijlaw_mc /\
          ht_bc_site (pc+132) stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s /\
          read RIP s = word pc /\ read RSP s = stack /\ read R14 s = q /\ read R15 s = w /\
          read R11 s = p /\ read RAX s = packed /\ read RDX s = mb /\ read RCX s = refid)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ tm = ht_bw_law f g ft gt var /\
            (~(refid = word 0) ==> nodes (val refid) (Var (ht_user var) (codomain ft)))))
     (ht_bc_frame stack)`;;

let HT_BW_VIEW = prove
 (`!pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s.
    ht_bc_site pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s ==>
    read (memory :> bytes64 stack) s = ra /\ ht_goal_graph nb tb mb names types nodes s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(INST [`s:x86state`,`t:x86state`] (SPEC_ALL HT_BC_READ)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_bc_frame;ht_claim_regs;ht_protected];
    REWRITE_TAC[ht_ba_graph] THEN SIMP_TAC[]]);;

let ht_bw_advance st last =
  SUBGOAL_THEN (vsubst [last,`v:x86state`]
    `ht_bc_site (pc+132) stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs v`)
    ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BW_SITE THEN EXISTS_TAC st THEN ASM_REWRITE_TAC[ht_dh_post;ht_claim_regs];
    ALL_TAC];;

let ht_bw_ro =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BC_RO THEN ASM_REWRITE_TAC[ht_dh_post;ht_claim_regs];;

let HT_BIJLAW_MACHINE = prove
 (ht_bijlaw_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BW_VIEW) THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES] o MATCH_MP HT_BW_EQ_BYTES) THEN
  MP_TAC(INST [`tm:term`,`p:term`] (SPEC_ALL HT_EQUATION_NODE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_EQ_HOLD)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_bw_ro;ALL_TAC] THEN
  ht_bw_advance `s:x86state` `t:x86state` THEN
  HT_CHAIN_TAC(INST [`read R9 t`,`j:int64`] (SPEC_ALL HT_BW_GATE)) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs] o MATCH_MP HT_BW_KEEP)) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THENL
   [ht_bw_ro;ALL_TAC] THEN
  ht_bw_advance `t:x86state` `u:x86state` THEN
  MP_TAC(INST [`pc+132`,`pc:num`;`read R8 t`,`i:int64`;`read R9 t`,`j:int64`]
    (SPEC_ALL HT_BIJCORE_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_bc_frame stack s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BC_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_BC_RO THEN ASM_REWRITE_TAC[ht_dh_post;ht_claim_regs];ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `ty = codomain ft` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPEC_ALL HT_BW_TYPED) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_bw_law;LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `refid = read R9 t` SUBST1_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `(nodes:num->term->bool) (val(read R9 t)) r` THEN ASM_REWRITE_TAC[]);;
