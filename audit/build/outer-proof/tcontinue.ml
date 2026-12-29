(* Bridge a read-only dispatch step to an arbitrary child contract. *)
needs "../outer-proof/tpair.ml";;

let ht_tm_cont = new_definition
 `ht_tm_cont pc base wire tb nodes named types names p il w d ok t <=>
    read RIP t = word(pc+607) \/
    read RIP t = word(pc+556) /\ ok \/
    ?pre q. pre t /\ ht_tm_cmp pc base wire tb nodes named types names p il w d pre q /\ (q ==> ok)`;;

let ht_tm_cont_spec =
 `!pc base wire tb nodes named types names p il w d s t ok.
    ht_tm_state pc base wire tb nodes named types names p il w d s /\ ht_sm_ro s t /\
    ht_tm_cont pc base wire tb nodes named types names p il w d ok t
    ==> eventually x86
     (\u. ht_tm_finish pc base wire tb nodes named types names p il w d ok u /\ ht_sm_keep w d s u) t`;;

let HT_TM_CONT = prove
 (ht_tm_cont_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tm_cont;ht_tm_cmp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ht_tm_rd_tac o MATCH_MP HT_SM_SAVED) MP_TAC)) THEN
  SUBGOAL_THEN `ht_tm_state pc base wire tb nodes named types names p il w d t` ASSUME_TAC THENL
   [ht_tm_resume_tac `d:num` `d:num` `s:x86state` THEN ASM_MESON_TAC[ht_tm_state];ALL_TAC] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_tm_finish];
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_tm_finish];
    FIRST_ASSUM (HT_CHAIN_TAC o check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) = "ensures")) THENL
     [ASM_REWRITE_TAC[];ALL_TAC]] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  BETA_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ht_tm_finish];MATCH_MP_TAC HT_SM_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let ht_tm_start =
  GEN_REWRITE_TAC RAND_CONV [ht_tm_cmp] THEN GEN_REWRITE_TAC RAND_CONV [ensures] THEN
  BETA_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_tm_state_tac `ht_tm_state pc base wire tb nodes named types names p il w d s`;;

let ht_tm_go_tac =
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun h -> MATCH_MP_TAC HT_TM_CONT THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MP_TAC h]]);;

let ht_tm_child pre q =
  DISJ2_TAC THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [pre;q] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[];CONJ_TAC];;
