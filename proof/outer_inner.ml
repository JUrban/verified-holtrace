(* The ordinary ten-rule handler may run with arbitrary extra facts
   about memory that its write sets leave alone. Keep those facts also
   on rejection, so the extension can execute its post-call branch. *)
needs "../outer-proof/specified_code.ml";;

let ht_inner_safe = new_definition
 `ht_inner_safe stack layout cells ends room limit pool base cap lb lc lh ids more <=>
    let ctx = FST layout in
    let body = word_sub stack (word 24) in
    let sp = word_sub body (word 8) in
    ht_ev_safe_area stack layout cells ends room limit pool base cap more /\
    ht_ev_safe more [(ht_visit_area sp,49152)] /\
    ht_ev_safe more (ht_slash_writes sp ctx lb lc lh ids)`;;

let ht_inner_body_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ns ptr ws goal more.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term goal /\ ht_sg_equipped pc /\
    ht_inner_safe stack layout cells ends room limit pool base cap lb lc lh ids more /\
    (!s. more s ==> ht_sg_goal (FST layout) ptr ws s) ==>
    let body = word_sub stack (word 24) in
    let ctx = FST layout in
    let save = ht_ev_save pc ctx lb lc lh ids
      (ht_ev_extra more (ht_drive_saved stack ra b x y)) ns in
    ht_drive_contract T pc body ctx
      (ht_i_state pool pc body layout classes
        (ht_ic_areas (word_sub body (word 8)) ctx cells ends room limit pool)
        base cap cells ends room limit (APPEND ht_ready_mc ht_ten_tail) save)
      save ([],goal)`;;

let HT_INNER_BODY = prove
 (ht_inner_body_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sg_layout;ht_ev_layout;ht_sg_equipped;ht_inner_safe;
    LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC (INST [`([]:term list,goal:term)`,`target:term list#term`] (SPEC_ALL HT_EV_BODY)) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ht_i_final] THEN MATCH_MP_TAC HT_SG_EOF THEN
  MAP_EVERY EXISTS_TAC [`ptr:int64`;`ws:int16 list`] THEN
  ASM_REWRITE_TAC[ht_sg_site;LET_DEF;LET_END_DEF] THEN CONJ_TAC THENL
   [SIMP_TAC[ht_ev_save;ht_ev_extra] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC HT_EV_KEEP THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXTRA_KEEP THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SAVED]);;

let HT_INNER_FRAME = prove
 (`!stack ra b x y more.
    ht_ev_safe more [(word_sub (word_sub stack (word 24)) (word 16),16)] ==>
    !s t. ht_drive_frame (word_sub stack (word 24)) s t ==>
    ht_ev_extra more (ht_drive_saved stack ra b x y) s ==>
    ht_ev_extra more (ht_drive_saved stack ra b x y) t`,
  REWRITE_TAC[ht_ev_safe;ht_ev_extra] THEN MESON_TAC[HT_DRIVE_SAVED;HT_DRIVE_PROTECTED]);;

let ht_inner_contract_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws goal more.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term goal /\ ht_sg_equipped pc /\
    ht_inner_safe stack layout cells ends room limit pool base cap lb lc lh ids more /\
    (!s. more s ==> ht_sg_goal (FST layout) ptr ws s) ==>
    ht_export_contract T pc (word_sub stack (word 24)) (FST layout)
      (ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap
          lb lc lh ids (ht_ev_extra more (ht_drive_saved stack ra b x y))))
      (ht_ev_extra more (ht_drive_saved stack ra b x y)) ([],goal)`;;

let HT_INNER_CONTRACT = prove
 (ht_inner_contract_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    LABEL_TAC "body" (REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP HT_INNER_BODY h)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_sg_layout;ht_ev_layout;ht_inner_safe;ht_ev_safe_area;
      LET_DEF;LET_END_DEF] h)) THEN
  MATCH_MP_TAC HT_EXPORT_CONTROL THEN
  EXISTS_TAC (vsubst [ht_t_ctx,`ctx:int64`] `ht_ev_save pc ctx lb lc lh ids
    (ht_ev_extra more (ht_drive_saved stack ra b x y))`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_ev_run;LET_DEF;LET_END_DEF] THEN GEN_TAC THEN MATCH_MP_TAC HT_EV_RESTRICT THEN
    USE_THEN "body" MATCH_ACCEPT_TAC;
    SIMP_TAC[ht_ev_save];
    MATCH_MP_TAC HT_INNER_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[ht_ev_run;LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] HT_EV_STEP) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_EXTRA_KEEP THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_SAVED THEN
  EXISTS_TAC (vsubst [ht_t_ctx,`ctx:int64`] `ht_slash_writes
    (word_sub (word_sub stack (word 24)) (word 8)) ctx lb lc lh ids`) THEN
  EXISTS_TAC `u:x86state` THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_ev_slash_place;LET_DEF;LET_END_DEF]) THEN
  ASM_REWRITE_TAC[]);;
