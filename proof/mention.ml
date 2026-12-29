(* The parameter ID must already denote Tyvar x in the graph. The only
   successful exit is reached while traversing a type inside the term. *)
needs "../../proof/mention_loop.ml";;

let ht_mn_body_spec =
 `!pc stack nb tb mb names types nodes x q tm p.
    types (val q) (Tyvar x) /\ nodes (val tm) p ==>
    ensures x86
     (\s. ht_mn_site pc stack nb tb mb names types nodes s /\
          read RIP s = word pc /\ read RSP s = stack /\ read RDI s = tb /\
          read RSI s = mb /\ read RDX s = q /\ read R8 s = tm)
     (ht_mn_post pc (MEM x (ht_tmvars p))) (ht_poly_keep stack)`;;

let HT_MN_BODY = prove
 (ht_mn_body_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_MN_READ) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`tm:int64`] HT_MN_START) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_MN_START_KEEP)) THEN ht_poly_static `s:x86state` `t:x86state` THEN
  let visit = REWRITE_RULE[ht_mn_visit]
    (SPECL (ht_seal_params @ [`x:string`;`MEM x (ht_tmvars p)`;`q:int64`;
      `ht_jobs_work [HInspect p]`;`word 16777216:int64`]) HT_MN_VISITS) in
  MP_TAC(SPECL [`[]:ht_seal_job list`;`word 0:int64`;`tm:int64`;`HInspect p`] visit) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ht_mn_task;ht_seal_ref;ht_mn_allow];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_mn_state;LENGTH;HT_SEAL_STORE;ARITH;ALL;LE_REFL] THEN
    MATCH_MP_TAC HT_MN_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ht_mn_lift]);;

let ht_mention_spec =
 `!pc stack nb tb mb names types nodes x q tm p ra.
    types (val q) (Tyvar x) /\ nodes (val tm) p ==>
    ensures x86
     (\s. ht_mn_site pc stack nb tb mb names types nodes s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = tb /\ read RSI s = mb /\ read RDX s = q /\ read R8 s = tm)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ MEM x (ht_tmvars p)))
     (ht_visit_post stack)`;;

let HT_MENTION_MACHINE = prove
 (ht_mention_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_MN_BODY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL (ht_seal_params @ [`s:x86state`;`t:x86state`]) HT_MN_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP HT_MN_READ)] THEN
  SUBGOAL_THEN `ht_visit_post stack s t /\ read RSP t = stack` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_poly_keep]) THEN ASM_REWRITE_TAC[ht_visit_post];ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP HT_VISIT_RA (ASSUME `ht_visit_post stack s t`)) THEN
  let ret flag = HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;flag] HT_MN_RETURN) THENL
    [ASM_REWRITE_TAC[];ALL_TAC] in
  REWRITE_TAC[ht_mn_post] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [ret `F`;ret `T`] THEN X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`stack:int64`;`t:x86state`;`u:x86state`] HT_SM_RETURN_KEEP) THEN
  ASM_SIMP_TAC[ht_sm_post]);;
