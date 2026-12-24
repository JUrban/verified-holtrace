(* The name branch preserves the supplied goal inside the loop state.
   The exit contract asks only for the caller's saved words. *)
needs "../outer-proof/specified_body.ml";;

let HT_SG_WEAKEN = prove
 (`!pc stack ctx run more keep.
    ht_slash_contract pc stack ctx run (ht_ev_extra more keep)
    ==> ht_slash_contract pc stack ctx run keep`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_slash_contract] THEN
  REPEAT (MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> MATCH_MP_TAC (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] HOARE_POSTCONDITION) th)) THEN
  SIMP_TAC[ht_ev_extra]);;

let ht_sg_contract_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws goal.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term goal /\ ht_sg_equipped pc ==>
    ht_export_contract T pc (word_sub stack (word 24)) (FST layout)
      (ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap
          lb lc lh ids (ht_ev_extra (ht_sg_goal (FST layout) ptr ws) (ht_drive_saved stack ra b x y))))
      (ht_drive_saved stack ra b x y) ([],goal)`;;

let HT_SG_CONTRACT = prove
 (ht_sg_contract_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    LABEL_TAC "body" (REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP HT_SG_BODY h)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_sg_layout;ht_ev_layout;LET_DEF;LET_END_DEF] h)) THEN
  MATCH_MP_TAC HT_EXPORT_CONTROL THEN
  EXISTS_TAC (vsubst [ht_t_ctx,`ctx:int64`] `ht_ev_save pc ctx lb lc lh ids
    (ht_ev_extra (ht_sg_goal ctx ptr ws) (ht_drive_saved stack ra b x y))`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_ev_run;LET_DEF;LET_END_DEF] THEN GEN_TAC THEN MATCH_MP_TAC HT_EV_RESTRICT THEN
    USE_THEN "body" MATCH_ACCEPT_TAC;
    SIMP_TAC[ht_ev_save;ht_ev_extra];
    MATCH_ACCEPT_TAC HT_DRIVE_SAVED;ALL_TAC] THEN
  MATCH_MP_TAC HT_SG_WEAKEN THEN
  EXISTS_TAC (vsubst [ht_t_ctx,`ctx:int64`] `ht_sg_goal ctx ptr ws`) THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[ht_ev_run;LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] HT_EV_STEP) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_EXTRA_KEEP THEN CONJ_TAC THENL [MATCH_MP_TAC HT_SG_SAFE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_SAVED THEN
  EXISTS_TAC (vsubst [ht_t_ctx,`ctx:int64`] `ht_slash_writes
    (word_sub (word_sub stack (word 24)) (word 8)) ctx lb lc lh ids`) THEN
  EXISTS_TAC `u:x86state` THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_ev_slash_place;LET_DEF;LET_END_DEF]) THEN
  ASM_REWRITE_TAC[]);;
