(* The set of allowed type variables comes from a supplied type. For C
   it is the type of the RHS. For A the new abstract type supplies the
   parameter list, including variables hidden inside the predicate. *)
needs "../../proof/seal_visit.ml";;

let ht_seal_any_body_spec =
 `!pc stack nb tb mb names types nodes ty tm rhs scheme.
    types (val ty) scheme /\ nodes (val tm) rhs ==>
    ensures x86
     (\s. ht_seal_site pc stack nb tb mb names types nodes s /\
          read RIP s = word pc /\ read RSP s = stack /\ read RDI s = tb /\
          read RSI s = mb /\ read RDX s = nb /\ read RCX s = ty /\ read R8 s = tm)
     (ht_seal_post pc (ht_sealed rhs [] /\ ALL (\x. MEM x (ht_tyvars scheme)) (ht_tmvars rhs)))
     (ht_poly_keep stack)`;;

let ht_seal_any_spec =
 `!pc stack nb tb mb names types nodes ty tm rhs scheme ra.
    types (val ty) scheme /\ nodes (val tm) rhs ==>
    ensures x86
     (\s. ht_seal_site pc stack nb tb mb names types nodes s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = tb /\ read RSI s = mb /\ read RDX s = nb /\ read RCX s = ty /\ read R8 s = tm)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
           ht_sealed rhs [] /\ ALL (\x. MEM x (ht_tyvars scheme)) (ht_tmvars rhs)))
     (ht_visit_post stack)`;;

let HT_SEAL_ANY_BODY = prove
 (ht_seal_any_body_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_READ) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_CODES) THEN
  SUBGOAL_THEN `val(tm:int64) < 2 EXP 32` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`word 0:int64`;`tm:int64`] HT_SEAL_UNPACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[VAL_WORD_0;ARITH];
    REWRITE_TAC[ht_seal_word;WORD_RULE `word_add (word_shl (word 0) 32) i:int64 = i`] THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ty:int64`;`tm:int64`] HT_SEAL_OPEN) THEN
  ANTS_TAC THENL
   [MP_TAC (CONJUNCT1(REWRITE_RULE[ht_seal_site] (ASSUME
      `ht_seal_site pc stack nb tb mb names types nodes s`))) THEN
    SPEC_TAC(`ht_visit_area stack`,`w:int64`) THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_INIT_KEEP)) THEN
  UNDISCH_THEN `read (memory :> bytes64 (ht_visit_area stack)) t = tm`
    (ASSUME_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_poly_keep] (ASSUME `ht_poly_keep stack s t`)) THEN
  let visit = REWRITE_RULE[ht_seal_visit] (SPECL (ht_seal_params @
    [`ht_jobs_work [HGather scheme;HInspect rhs]`;`word 16777216:int64`]) HT_SEAL_VISITS) in
  MP_TAC(SPECL [`[]:ht_seal_job list`;`[HInspect rhs]`;`word 2:int64`;`ty:int64`;
                `HGather scheme`] visit) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_seal_ref];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_seal_state;LENGTH;HT_SEAL_STORE;ARITH;LE_REFL;ht_cell;WORD_ADD_0;ht_seal_ref] THEN
    MATCH_MP_TAC HT_SEAL_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ht_seal_lift `t:x86state` THEN REWRITE_TAC[HT_SEAL_GATHER]]);;

let HT_SEAL_ANY = prove
 (ht_seal_any_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_seal_params @ [`ty:int64`;`tm:int64`;`rhs:term`;`scheme:type`]) HT_SEAL_ANY_BODY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL (ht_seal_params @ [`s:x86state`;`t:x86state`]) HT_SEAL_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_READ)] THEN
  SUBGOAL_THEN `ht_visit_post stack s t /\ read RSP t = stack` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_poly_keep]) THEN ASM_REWRITE_TAC[ht_visit_post];ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP HT_VISIT_RA (ASSUME `ht_visit_post stack s t`)) THEN
  let ret flag = HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;flag] HT_SEAL_RETURN) THENL
    [ASM_REWRITE_TAC[];ALL_TAC] in
  REWRITE_TAC[ht_seal_post] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [ret `F`;ret `T`] THEN X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`stack:int64`;`t:x86state`;`u:x86state`] HT_SM_RETURN_KEEP) THEN
  ASM_SIMP_TAC[ht_sm_post]);;

let HT_SEAL_BODY = GEN_ALL(INST [`typeof rhs`,`scheme:type`] (SPEC_ALL HT_SEAL_ANY_BODY));;
let HT_SEAL_SUBROUTINE =
  let vs,_ = strip_forall(concl HT_SEAL_ANY) in
  GENL (subtract vs [`scheme:type`])
    (INST [`typeof rhs`,`scheme:type`] (SPEC_ALL HT_SEAL_ANY));;
