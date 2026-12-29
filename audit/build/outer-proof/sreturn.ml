(* The private entry convention allows repeated comparisons with the
   same substitution table. Only scratch below the return address can
   change. Both exits return a definite Boolean. *)
needs "../outer-proof/stree.ml";;
needs "../outer-proof/visit_run.ml";;

let ht_sm_args_keep = new_definition
 `ht_sm_args_keep s t <=>
    ht_claim_regs s t /\ read RDI t = read RDI s /\ read RSI t = read RSI s /\
    read RDX t = read RDX s /\ read RCX t = read RCX s /\ read R8 t = read R8 s`;;

let ht_sm_post = new_definition
 `ht_sm_post stack s t <=> ht_sm_args_keep s t /\ ht_visit_post stack s t`;;

let HT_SM_POST_JOIN = prove
 (`!stack s t u. ht_sm_post stack s t /\ ht_sm_post stack t u ==> ht_sm_post stack s u`,
  REWRITE_TAC[ht_sm_post;ht_sm_args_keep;ht_claim_regs] THEN MESON_TAC[HT_VISIT_AFTER]);;

let ht_sm_open_frame = new_definition
 `ht_sm_open_frame = MAYCHANGE [RIP;RBP;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_SM_OPEN_KEEP = prove
 (`!s t. ht_sm_open_frame s t ==> ht_sm_args_keep s t /\ read RSP t = read RSP s /\
    read R9 t = read R9 s /\ read R10 t = read R10 s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_sm_open_frame;ht_sm_args_keep;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SM_OPEN = prove
 (`!pc stack. ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\ read RIP s = word pc /\ read RSP s = stack)
     (\s. read RIP s = word(pc+16) /\ read R14 s = word 0 /\ read R15 s = ht_visit_area stack)
     ht_sm_open_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_open_frame;SOME_FLAGS;ht_visit_area] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SMATCH_EXEC (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let ht_sm_return_frame = new_definition
 `ht_sm_return_frame = MAYCHANGE [RIP;RAX;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_SM_RETURN_KEEP = prove
 (`!stack s t. ht_sm_return_frame s t ==> ht_sm_post stack s t`,
  REWRITE_TAC[ht_sm_post;ht_sm_return_frame;ht_sm_args_keep;ht_visit_post;
              ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `!s t. (MAYCHANGE [RIP;RAX;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s` MP_TAC THENL
   [HT_READ_FRAME_TAC;DISCH_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_X_ASSUM (fun th -> ASSUME_TAC (MATCH_MP th h))) THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM (K ALL_TAC) THEN POP_ASSUM MP_TAC THEN HT_READ_FRAME_TAC);;

let HT_SM_RETURN = prove
 (`!pc stack ra ok. ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          (if ok then read RIP s = word(pc+214) /\ read R14 s = word 0
           else read RIP s = word(pc+245)))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ok then word 1 else word 0)
     ht_sm_return_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THENL
   [X86_STEPS_TAC HT_SMATCH_EXEC (1--4);X86_STEPS_TAC HT_SMATCH_EXEC [1;2]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SM_KEPT = prove
 (`!stack d s t. ht_sm_keep (ht_visit_area stack) d s t ==>
    ht_sm_post stack s t /\ read RSP t = read RSP s`,
  REWRITE_TAC[ht_sm_post;ht_sm_args_keep;ht_visit_post;ht_sm_keep;ht_sm_regs] THEN MESON_TAC[]);;

let ht_smatch_spec =
 `!pc base masks nodes named types p il w stack ra a b l r.
    w = ht_visit_area stack /\ nodes (val a) l /\ nodes (val b) r ==>
    ensures x86
     (\s. ht_sm_site pc base masks nodes named types p il w s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = base /\ read RSI s = masks /\ read RDX s = p /\
          read RCX s = word(LENGTH il) /\ read R8 s = word_zx (ht_smask (ht_named_id named) il) /\
          read R9 s = a /\ read R10 s = b)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_lreplace (ht_simage il) l = r))
     (ht_sm_post stack)`;;

let HT_SMATCH_SUBROUTINE = prove
 (ht_smatch_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let site = ASSUME `ht_sm_site pc base masks nodes named types p il w s` in
  let code h = ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_sm_reads] (MATCH_MP HT_SM_SITE h))) in
  code site THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`] HT_SM_OPEN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o MATCH_MP HT_SM_OPEN_KEEP)) THEN
  SUBGOAL_THEN `ht_sm_post stack s u` ASSUME_TAC THENL
   [REWRITE_TAC[ht_sm_post] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VISIT_BEFORE THEN
    ASM_MESON_TAC[ht_sm_args_keep];ALL_TAC] THEN
  MP_TAC(SPECL [`a:int64`;`b:int64`;`r:ht_local`;`0`]
    (REWRITE_RULE[ht_sm_contract] (SPECL (ht_sm_args @ [`l:ht_local`]) HT_SM_TREE))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0];DISCH_THEN HT_CHAIN_TAC] THENL
   [REWRITE_TAC[ht_sm_state] THEN
    UNDISCH_TAC `ht_sm_args_keep s u` THEN REWRITE_TAC[ht_sm_args_keep] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_ADVANCE THEN EXISTS_TAC `s:x86state` THEN
    REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "result")
    (STRIP_ASSUME_TAC o MATCH_MP HT_SM_KEPT o REWRITE_RULE[ASSUME `w = ht_visit_area stack`])) THEN
  SUBGOAL_THEN `ht_sm_post stack s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SM_POST_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let post = CONJUNCT2 (REWRITE_RULE [ht_sm_post] (ASSUME `ht_sm_post stack s t`)) in
  ASSUME_TAC (MATCH_MP HT_VISIT_RA post) THEN
  code (MATCH_MP HT_SM_ADVANCE (CONJ site
    (REWRITE_RULE[GSYM(ASSUME `w = ht_visit_area stack`)](CONJUNCT2(REWRITE_RULE[ht_visit_post] post))))) THEN
  REMOVE_THEN "result" (DISJ_CASES_THEN STRIP_ASSUME_TAC o REWRITE_RULE[ht_sm_finish]) THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`F`] HT_SM_RETURN);
    FIRST_ASSUM (ASSUME_TAC o last o CONJUNCTS o REWRITE_RULE[ht_sm_state] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_sm_state`)) THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`T`] HT_SM_RETURN)] THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_POST_JOIN THEN EXISTS_TAC `t:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_RETURN_KEEP THEN ASM_REWRITE_TAC[]);;
