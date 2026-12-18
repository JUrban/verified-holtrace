(* The outer list can contain multiple terms with the same image.
   The inner cursor restarts even after an earlier successful match. *)
needs "../../proof/scover_try.ml";;

let ht_cv_end = new_definition
 `ht_cv_end pc x y start rev ls rs il s <=>
    read R11 s = x /\ read R14 s = y /\ read R15 s = start /\ read RBP s = rev /\
    (read RIP s = word(pc+35) \/ read RIP s = word(pc+38) /\
       ALL (\l. EX (ht_sc_match rev il l) rs) ls)`;;

let ht_cv_loop_spec =
 `!ls pc stack ctx slots cache base masks nodes named types p il roots a b x y start rev rs.
    ht_cv_list roots a x ls /\ ht_cv_list roots start y rs ==>
    ensures x86
     (\s. ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots s /\
          read RIP s = word pc /\ read RSP s = stack /\ ht_sc_cursors a b x y start rev s)
     (\s. read RSP s = stack /\ ht_cv_end pc x y start rev ls rs il s)
     (ht_sc_post stack 49216)`;;

let ht_scover_spec =
 `!pc stack ctx slots cache base masks nodes named types p il roots a b x y start rev ra ls rs.
    ht_cv_list roots a x ls /\ ht_cv_list roots start y rs ==>
    ensures x86
     (\s. ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots s /\
          read RIP s = word pc /\ read RSP s = stack /\ ht_sc_cursors a b x y start rev s /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read R11 s = x /\ read R14 s = y /\ read R15 s = start /\ read RBP s = rev /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ALL (\l. EX (ht_sc_match rev il l) rs) ls))
     (ht_sc_post stack 49216)`;;

let HT_CV_LOOP = prove
 (ht_cv_loop_spec,
  let env = ASSUME ht_cv_env_tm in
  let body =
    REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_cv_list] THEN STRIP_TAC THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ASSUME_TAC(MATCH_MP HT_CV_BYTES env) THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`;`x:int64`;`y:int64`;
       `start:int64`;`rev:int64`] HT_CV_OUTER) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (fun h -> ht_cv_read_keep h env)) in
  LIST_INDUCT_TAC THENL
   [body THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_sc_cursors]) THEN ASM_REWRITE_TAC[ht_cv_end;ALL];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN body] THEN
  let push = ASSUME `ht_sc_post stack 49216 s u` in
  MP_TAC(SPECL ([`rs:ht_local list`] @ ht_cv_args @
    [`a:int64`;`start:int64`;`x:int64`;`y:int64`;`start:int64`;`rev:int64`;`h:ht_local`])
    HT_CV_SEARCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_TAC `ht_sc_cursors a (if a:int64 = x then b else start) x y start rev u` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (fun post -> ht_cv_advance env (MATCH_MP HT_SC_JOIN (CONJ push post)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_sc_cursors]) THEN ASM_REWRITE_TAC[ht_cv_end];ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih -> MP_TAC(SPECL (ht_cv_args @
    [`word_add a (word 8):int64`;`b':int64`;`x:int64`;`y:int64`;`start:int64`;
     `rev:int64`;`rs:ht_local list`]) ih)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (fun post -> ASSUME_TAC(MATCH_MP HT_SC_JOIN (CONJ
       (ASSUME `ht_sc_post stack 49216 s v`) post)))) THEN
  REWRITE_TAC[ht_cv_end;ALL] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]);;

let HT_SC_RET_POST = prove
 (`!stack n s t. ht_sm_return_frame s t ==> ht_sc_post stack n s t`,
  SUBGOAL_THEN `!s t. ht_sm_return_frame s t ==> ht_sm_args_keep s t /\ read memory t = read memory s`
   MP_TAC THENL
   [REWRITE_TAC[ht_sm_return_frame;ht_sm_args_keep;ht_claim_regs] THEN HT_READ_FRAME_TAC;
    MESON_TAC[HT_SC_RO]]);;

let HT_SCOVER = prove
 (ht_scover_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL ([`ls:ht_local list`] @ ht_cv_args @ [`a:int64`;`b:int64`;`x:int64`;
    `y:int64`;`start:int64`;`rev:int64`;`rs:ht_local list`]) HT_CV_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun h ->
    ht_cv_advance (ASSUME ht_cv_env_tm) h THEN
    ASSUME_TAC(MATCH_MP HT_SC_RA (CONJ (ARITH_RULE `49216+8 <= 2 EXP 64`) h)))) THEN
  let ret ok = HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;ok;`x:int64`;
       `y:int64`;`start:int64`;`rev:int64`] HT_CV_RETURN) THENL [ASM_REWRITE_TAC[];ALL_TAC] in
  REWRITE_TAC[ht_cv_end] THEN STRIP_TAC THENL [ret `F`;ret `T`] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SC_JOIN THEN EXISTS_TAC `u:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SC_RET_POST THEN ASM_REWRITE_TAC[]);;
