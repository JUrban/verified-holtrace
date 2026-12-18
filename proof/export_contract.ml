(* Combine both branch contracts for the export-enabled loop. *)
needs "../../proof/export_step.ml";;

let ht_ev_layout = new_definition
 `ht_ev_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids <=>
    let body = word_sub stack (word 24) in
    ht_ev_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids /\
    ht_ev_slash_place pc body layout classes pool base cap cells ends room limit
      (APPEND ht_ready_mc ht_ten_tail) lb lc lh ids /\
    ht_room_for (FST layout) (ht_slash_writes (word_sub body (word 8)) (FST layout) lb lc lh ids) a bs`;;

let ht_ev_run = new_definition
 `ht_ev_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids keep ns =
    let body = word_sub stack (word 24) in
    let ctx = FST layout in
    let sp = word_sub body (word 8) in
    ht_ev_restrict ctx (ht_slash_writes sp ctx lb lc lh ids)
      (ht_i_state pool pc body layout classes (ht_ic_areas sp ctx cells ends room limit pool)
        base cap cells ends room limit (APPEND ht_ready_mc ht_ten_tail)
        (ht_ev_save pc ctx lb lc lh ids keep ns))`;;

let ht_ev_contract_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y.
    ht_ev_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ==>
    ht_export_contract T pc (word_sub stack (word 24)) (FST layout)
      (ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap
          lb lc lh ids (ht_drive_saved stack ra b x y))) (ht_drive_saved stack ra b x y) ht_beta_sequent`;;


let HT_EV_CONTRACT = prove
 (ht_ev_contract_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ev_layout;LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inner") STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HT_EXPORT_CONTROL THEN
  EXISTS_TAC (vsubst [ht_t_ctx,`ctx:int64`] `ht_ev_save pc ctx lb lc lh ids (ht_drive_saved stack ra b x y)`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_ev_run;LET_DEF;LET_END_DEF] THEN GEN_TAC THEN MATCH_MP_TAC HT_EV_RESTRICT THEN
    USE_THEN "inner" (fun h -> MATCH_ACCEPT_TAC
      (REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP HT_EV_INNER h)));
    SIMP_TAC[ht_ev_save];
    MATCH_ACCEPT_TAC HT_DRIVE_SAVED;ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[ht_ev_run;LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] HT_EV_STEP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_SAVED THEN
  EXISTS_TAC (vsubst [ht_t_ctx,`ctx:int64`] `ht_slash_writes
    (word_sub (word_sub stack (word 24)) (word 8)) ctx lb lc lh ids`) THEN
  EXISTS_TAC `s:x86state` THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_ev_slash_place;LET_DEF;LET_END_DEF]) THEN
  ASM_REWRITE_TAC[]);;
