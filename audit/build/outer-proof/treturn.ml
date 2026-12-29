(* The complete INST_TYPE image comparison, from entry to RET. *)
needs "../outer-proof/ttree.ml";;

let HT_TM_OPEN = prove
 (`!pc stack. ensures x86
     (\s. bytes_loaded s (word pc) ht_tmatch_mc /\ read RIP s = word pc /\ read RSP s = stack)
     (\s. read RIP s = word(pc+16) /\ read R14 s = word 0 /\ read R15 s = ht_visit_area stack)
     ht_sm_open_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_open_frame;SOME_FLAGS;ht_visit_area] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TMATCH_EXEC (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let HT_TM_RETURN = prove
 (`!pc stack ra ok. ensures x86
     (\s. bytes_loaded s (word pc) ht_tmatch_mc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          (if ok then read RIP s = word(pc+556) /\ read R14 s = word 0
           else read RIP s = word(pc+607)))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ok then word 1 else word 0)
     ht_sm_return_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THENL
   [X86_STEPS_TAC HT_TMATCH_EXEC (1--4);X86_STEPS_TAC HT_TMATCH_EXEC [1;2]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_tmatch_spec =
 `!pc base wire tb nodes named types names p il w stack ra a b l r.
    w = ht_visit_area stack /\ nodes (val a) l /\ nodes (val b) r ==>
    ensures x86
     (\s. ht_tm_site pc base wire tb nodes named types names p il w s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = base /\ read RSI s = wire /\ read RDX s = p /\
          read RCX s = word(LENGTH il) /\ read R8 s = tb /\
          read R9 s = a /\ read R10 s = b)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_linst il l = r))
     (ht_sm_post stack)`;;

let HT_TMATCH_SUBROUTINE = prove
 (ht_tmatch_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let site = ASSUME `ht_tm_site pc base wire tb nodes named types names p il w s` in
  let code h = ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_tm_reads] (MATCH_MP HT_TM_SITE h))) in
  code site THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`] HT_TM_OPEN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o MATCH_MP HT_SM_OPEN_KEEP)) THEN
  SUBGOAL_THEN `ht_sm_post stack s u` ASSUME_TAC THENL
   [REWRITE_TAC[ht_sm_post] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VISIT_BEFORE THEN
    ASM_MESON_TAC[ht_sm_args_keep];ALL_TAC] THEN
  MP_TAC(SPECL [`a:int64`;`b:int64`;`r:ht_local`;`0`]
    (REWRITE_RULE[ht_tm_local;ht_tm_cmp;ht_tm_go] (SPECL (ht_tm_args @ [`l:ht_local`]) HT_TM_TREE))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0];DISCH_THEN HT_CHAIN_TAC] THENL
   [REWRITE_TAC[ht_tm_state] THEN
    UNDISCH_TAC `ht_sm_args_keep s u` THEN REWRITE_TAC[ht_sm_args_keep] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TM_ADVANCE THEN EXISTS_TAC `s:x86state` THEN
    REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "result")
    (STRIP_ASSUME_TAC o MATCH_MP HT_SM_KEPT o REWRITE_RULE[ASSUME `w = ht_visit_area stack`])) THEN
  SUBGOAL_THEN `ht_sm_post stack s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SM_POST_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let post = CONJUNCT2 (REWRITE_RULE [ht_sm_post] (ASSUME `ht_sm_post stack s t`)) in
  ASSUME_TAC (MATCH_MP HT_VISIT_RA post) THEN
  code (MATCH_MP HT_TM_ADVANCE (CONJ site
    (REWRITE_RULE[GSYM(ASSUME `w = ht_visit_area stack`)](CONJUNCT2(REWRITE_RULE[ht_visit_post] post))))) THEN
  REMOVE_THEN "result" (DISJ_CASES_THEN STRIP_ASSUME_TAC o REWRITE_RULE[ht_tm_finish]) THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`F`] HT_TM_RETURN);
    FIRST_ASSUM (ASSUME_TAC o last o CONJUNCTS o REWRITE_RULE[ht_tm_state] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_tm_state`)) THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`T`] HT_TM_RETURN)] THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_POST_JOIN THEN EXISTS_TAC `t:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_RETURN_KEEP THEN ASM_REWRITE_TAC[]);;
