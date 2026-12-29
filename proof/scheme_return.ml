(* The private entry convention takes two type IDs in RSI and RDX.
   This theorem is independent of the source of the declaration. *)
needs "../../proof/scheme_pair.ml";;
needs "../../proof/opaque.ml";;

let ht_poly_open_frame = new_definition
 `ht_poly_open_frame = MAYCHANGE [RIP;RBP;R14;R15;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_POLY_OPEN_KEEP = prove
 (`!s t. ht_poly_open_frame s t ==>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\ ht_claim_regs s t /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_poly_open_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_POLY_OPEN = prove
 (`!pc stack a b. ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RIP s = word pc /\ read RSP s = stack /\
          read RSI s = a /\ read RDX s = b)
     (\s. if b = a then read RIP s = word(pc+294)
          else read RIP s = word(pc+27) /\ read R14 s = word 0 /\ read R15 s = ht_visit_area stack /\
               read RCX s = word 0 /\ read RBP s = word 16777216)
     ht_poly_open_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_poly_open_frame;SOME_FLAGS;ht_visit_area] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCHEME_EXEC [1] THEN
  ht_poly_branch `b:int64 = a` 2 THENL [ALL_TAC;X86_STEPS_TAC HT_SCHEME_EXEC (3--6)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let HT_POLY_RETURN = prove
 (`!pc stack ra ok. ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          read RIP s = word(pc + (if ok then 294 else 291)))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ok then word 1 else word 0)
     ht_sm_return_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCHEME_EXEC [1;2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_guarded_instance = new_definition
 `ht_guarded_instance l r <=>
    ?sub. ALL (\p. ~(FST p = Ind)) sub /\ TYPE_SUBST sub l = r`;;

let ht_poly_body_spec =
 `!pc stack tb names types a b l r.
    types (val a) l /\ types (val b) r ==>
    ensures x86
     (\s. ht_poly_site pc stack tb names types s /\
          read RIP s = word pc /\ read RSP s = stack /\
          read RDI s = tb /\ read RSI s = a /\ read RDX s = b)
     (ht_poly_post pc (ht_guarded_instance l r)) (ht_poly_keep stack)`;;

let ht_scheme_spec =
 `!pc stack tb names types a b l r ra.
    types (val a) l /\ types (val b) r ==>
    ensures x86
     (\s. ht_poly_site pc stack tb names types s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = tb /\ read RSI s = a /\ read RDX s = b)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ (ht_guarded_instance l r)))
     (ht_visit_post stack)`;;

let HT_POLY_BODY = prove
 (ht_poly_body_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_POLY_READ) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`a:int64`;`b:int64`] HT_POLY_OPEN) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_POLY_OPEN_KEEP)) THEN ht_poly_static `s:x86state` `t:x86state` THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_poly_post] THEN
    DISJ2_TAC THEN REWRITE_TAC[ht_guarded_instance] THEN
    EXISTS_TAC `[]:(type#type)list` THEN REWRITE_TAC[HT_TYPE_SUBST_ID;ALL] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_poly_site;ht_codes]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  let pair = REWRITE_RULE[ht_poly_pair] (SPECL (ht_poly_params @ [`ht_type_work l`;`word 16777216:int64`]) HT_POLY_PAIRS) in
  MP_TAC(SPECL [`[]:(type#type)list`;`[]:(type#type)list`;`a:int64`;`b:int64`;`l:type`;`r:type`] pair) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_poly_state;ht_poly_go;LENGTH;LE_0;ht_poly_pairs;ht_scheme_work;ADD_CLAUSES;LE_REFL] THEN
    MATCH_MP_TAC HT_POLY_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ht_poly_lift `t:x86state` THEN REWRITE_TAC[APPEND;HT_POLY_ROOT;ht_guarded_instance]]);;

let HT_SCHEME_SUBROUTINE = prove
 (ht_scheme_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_poly_params @ [`a:int64`;`b:int64`;`l:type`;`r:type`]) HT_POLY_BODY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL (ht_poly_params @ [`s:x86state`;`t:x86state`]) HT_POLY_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP HT_POLY_READ)] THEN
  SUBGOAL_THEN `ht_visit_post stack s t /\ read RSP t = stack` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_poly_keep]) THEN ASM_REWRITE_TAC[ht_visit_post];ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP HT_VISIT_RA (ASSUME `ht_visit_post stack s t`)) THEN
  let ret flag = HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;flag] HT_POLY_RETURN) THENL
    [ASM_REWRITE_TAC[];ALL_TAC] in
  REWRITE_TAC[ht_poly_post] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [ret `F`;ret `T`] THEN X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`stack:int64`;`t:x86state`;`u:x86state`] HT_SM_RETURN_KEEP) THEN
  ASM_SIMP_TAC[ht_sm_post]);;

(* Keep the matcher guard in the result. Typed consumers need the
   exclusion of private type codes when using a C definition. *)
let ht_guarded_origin = new_definition
 `ht_guarded_origin env name ty <=>
    ?rhs. ht_origin env name = SOME rhs /\ ht_guarded_instance (typeof rhs) ty`;;

let HT_GUARDED_ORIGIN = prove
 (`!env name ty. ht_guarded_origin env name ty ==> ht_specializes env name ty`,
  REWRITE_TAC[ht_guarded_origin;ht_guarded_instance;HT_SPECIALIZES] THEN MESON_TAC[]);;

let HT_SCHEME_DEFINED = prove
 (`!pc stack tb names types a b env name rhs ty ra.
    ht_origin env name = SOME rhs /\ types (val a) (typeof rhs) /\ types (val b) ty ==>
    ensures x86
     (\s. ht_poly_site pc stack tb names types s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = tb /\ read RSI s = a /\ read RDX s = b)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_guarded_origin env name ty))
     (ht_visit_post stack)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_guarded_origin;option_INJ;UNWIND_THM2;UNWIND_THM1] THEN
  MATCH_MP_TAC HT_SCHEME_SUBROUTINE THEN ASM_REWRITE_TAC[]);;
