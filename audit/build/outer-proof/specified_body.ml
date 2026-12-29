(* The goal buffer must survive every step of the main loop, including
   the optional name branch. No restrictions on its contents here. *)
needs "../outer-proof/export_contract.ml";;
needs "../outer-proof/specified_eof.ml";;

let ht_sg_layout = new_definition
 `ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws <=>
    let ctx = FST layout in
    let body = word_sub stack (word 24) in
    let sp = word_sub body (word 8) in
    let sp' = word_sub sp (word 16) in
    let clear = ht_sg_clear ctx ptr ws in
    let area = [(ht_visit_area sp,3145728)] in
    ht_ev_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids /\
    ht_sg_place (pc+6691) sp layout ptr ws /\
    nonoverlapping (word pc,LENGTH ht_drive_mc) (ht_visit_area sp,3145728) /\
    ht_ev_clear pc ctx lb lc lh ids area /\ ALL (nonoverlapping (body,32)) area /\
    clear [(word_sub stack (word 32),32)] /\
    clear [(word_sub body (word 16),16)] /\
    clear (ht_writable layout sp) /\
    clear (ht_qwrites body ctx) /\
    clear (ht_sq_writes sp ctx base cap) /\
    clear (ht_t_writes sp ctx cells ends room limit) /\
    clear (ht_pc_writes sp' pool) /\
    clear (ht_iv_writes sp' base cap) /\
    clear (ht_slash_writes sp ctx lb lc lh ids)`;;

let ht_sg_equipped = new_definition
 `ht_sg_equipped pc <=> !s. bytes_loaded s (word(pc+6622)) ht_target_mc ==>
      bytes_loaded s (word(pc+6691)) ht_expect_mc`;;

let HT_SG_SAFE = prove
 (`!ctx ptr ws writes. ht_sg_clear ctx ptr ws writes ==> ht_ev_safe (ht_sg_goal ctx ptr ws) writes`,
  REWRITE_TAC[ht_ev_safe] THEN MESON_TAC[HT_SG_KEEP]);;

let ht_sg_body_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ns ptr ws goal.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term goal /\ ht_sg_equipped pc ==>
    let body = word_sub stack (word 24) in
    let ctx = FST layout in
    let save = ht_ev_save pc ctx lb lc lh ids
      (ht_ev_extra (ht_sg_goal ctx ptr ws) (ht_drive_saved stack ra b x y)) ns in
    ht_drive_contract T pc body ctx
      (ht_i_state pool pc body layout classes
        (ht_ic_areas (word_sub body (word 8)) ctx cells ends room limit pool)
        base cap cells ends room limit (APPEND ht_ready_mc ht_ten_tail) save)
      save ([],goal)`;;

let HT_SG_BODY = prove
 (ht_sg_body_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sg_layout;ht_ev_layout;ht_sg_equipped;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN
  MP_TAC (INST [vsubst [ht_t_ctx,`ctx:int64`] `ht_sg_goal ctx ptr ws`,`more:x86state->bool`;
      `([]:term list,goal:term)`,`target:term list#term`] (SPEC_ALL HT_EV_BODY)) THEN
  ASM_REWRITE_TAC[ht_ev_safe_area;LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_SG_SAFE THEN ASM_REWRITE_TAC[ht_sg_clear;ALL];DISCH_THEN MATCH_MP_TAC] THEN
  REWRITE_TAC[ht_i_final] THEN MATCH_MP_TAC HT_SG_EOF THEN
  MAP_EVERY EXISTS_TAC [`ptr:int64`;`ws:int16 list`] THEN
  ASM_REWRITE_TAC[ht_sg_site;LET_DEF;LET_END_DEF] THEN CONJ_TAC THENL
   [SIMP_TAC[ht_ev_save;ht_ev_extra];ALL_TAC] THEN
  MATCH_MP_TAC HT_EV_KEEP THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXTRA_KEEP THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_SG_SAFE THEN ASM_MESON_TAC[ht_sg_place];
    ASM_MESON_TAC[HT_SAVED]]);;
