(* The ordinary path reuses the ten-rule queue and validator for each
   fixed list of already assigned theorem names. *)
needs "../../proof/export_extra.ml";;

let ht_ev_place = new_definition
 `ht_ev_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids <=>
    let ctx = FST layout in
    let body = word_sub stack (word 24) in
    let sp = word_sub body (word 8) in
    let sp' = word_sub sp (word 16) in
    let clear = ht_ev_clear pc ctx lb lc lh ids in
    ht_suite_layout ht_ten_tail a bs pc stack layout classes cells ends room limit pool base cap /\
    ht_ten_space (pc+8038) sp' base cap layout pool cells ends room limit /\
    clear [(word_sub stack (word 32),32)] /\
    clear [(word_sub body (word 16),16)] /\
    clear (ht_writable layout sp) /\
    clear (ht_qwrites body ctx) /\
    clear (ht_sq_writes sp ctx base cap) /\
    clear (ht_t_writes sp ctx cells ends room limit) /\
    clear (ht_pc_writes sp' pool) /\
    clear (ht_iv_writes sp' base cap)`;;

let ht_ev_cases_spec =
 `!allow a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ns more target.
    ht_ev_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids /\
    ht_ev_safe_for allow stack layout cells ends room limit pool base cap more ==>
    let body = word_sub stack (word 24) in
    let ctx = FST layout in
    let save = ht_ev_save pc ctx lb lc lh ids (ht_ev_extra more (ht_drive_saved stack ra b x y)) ns in
    let run = ht_i_state pool pc body layout classes
        (ht_ic_areas (word_sub body (word 8)) ctx cells ends room limit pool)
        base cap cells ends room limit (APPEND ht_ready_mc ht_ten_tail) save in
    ht_i_final pc body ctx run save target ==>
    ht_record_contract ht_drive_route allow T pc body ctx run save target`;;

let HT_EV_CASES = prove
 (ht_ev_cases_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ev_place;ht_ev_safe_for;ht_suite_layout;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ht_i_state]) THEN
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let ctx = mk_icomb(`FST:A#B->A`,layout) in
  let sp = `word_sub (word_sub stack (word 24)) (word 8):int64` in
  let areas = list_mk_comb(`ht_ic_areas`,[sp;ctx;`cells:int64`;`ends:int64`;
    `room:num`;`limit:num`;mk_var("pool",type_of ht_projection_tm)]) in
  let spans = list_mk_comb(`ht_i_areas`,[ctx;`base:int64`;`cap:num`;areas]) in
  let take name = FIRST_ASSUM (LABEL_TAC name o check (fun th ->
    fst(strip_comb(concl th)) = mk_const(name,[]))) in
  take "ht_queue_boot" THEN take "ht_i_place" THEN take "ht_link_place" THEN
  W(fun (asl,_) ->
    let pending = MATCH_MP HT_I_LINK_PENDING
      (CONJ (assoc "ht_i_place" asl) (assoc "ht_link_place" asl)) in
    let queue = CONJUNCT1(CONJUNCT2(REWRITE_RULE[ht_queue_boot] (assoc "ht_queue_boot" asl))) in
    let place = CONJUNCT1(REWRITE_RULE[ht_queue_place] queue) in
    let stable = SPEC spans (MATCH_MP HT_QUEUE_AUX_STABLE
      (CONJ queue (CONJUNCT1(REWRITE_RULE[ht_aux_pending] pending)))) in
    let regs = [`ra:int64`;`b:int64`;`x:int64`;`y:int64`] in
    let frame = SPECL regs (MATCH_MP HT_AUX_FRAME (CONJ place stable)) in
    let fixed = SPECL regs (MATCH_MP HT_QUEUE_SAVED_STABLE (CONJ queue pending)) in
    MAP_EVERY ASSUME_TAC [queue;place;frame;MATCH_MP HT_AUX_DRIVE frame;fixed]) THEN
  REWRITE_TAC[ht_i_state] THEN MATCH_MP_TAC HT_CONTROL_CASES THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC HT_EV_AUX THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_EXTRA_AUX THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_EXTRA_DRIVE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC HT_QUEUE_CORE THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_EXTRA_DRIVE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_EV_QUEUE THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXTRA_QUEUE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[ht_i_state] HT_I_DRIVER) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_EV_KEEP THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXTRA_KEEP THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_sq_place;LET_DEF;LET_END_DEF] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_sq_place`)) THEN ASM_MESON_TAC[HT_SAVED];
    MATCH_MP_TAC HT_EV_MEMORY THEN MATCH_MP_TAC HT_EXTRA_MEMORY THEN ASM_REWRITE_TAC[HT_CHECK_SAVED];
    REWRITE_TAC[ht_i_stable] THEN
    MATCH_MP_TAC (MESON[] `!f k r. (!s t. f s t ==> (k s ==> k t) /\
      (!a bs st. r a bs st s ==> r a bs st t)) ==>
      (!s t. f s t ==> !a bs st. r a bs st s ==> r a bs st t)`) THEN
    EXISTS_TAC (vsubst [ht_t_ctx,`ctx:int64`]
      `ht_ev_save pc ctx lb lc lh ids (ht_ev_extra more (ht_drive_saved stack ra b x y)) ns`) THEN
    MATCH_MP_TAC HT_READY_CORE THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXTRA_DRIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[ht_i_state] (SPEC `ht_ten_tail` HT_IC_CLOSE)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_SUITE_TEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ic_shared;ht_ic_place;ht_ic_pass;LET_DEF;LET_END_DEF] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_ic_shared`)) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_EV_KEEP THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXTRA_KEEP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_IC_SAVED THEN
  MAP_EVERY EXISTS_TAC [`pc:num`;mk_var("layout",type_of ht_layout_tm);
     `classes:int64`;`APPEND ht_ready_mc ht_ten_tail`] THEN ASM_REWRITE_TAC[]);;


let ht_ev_body_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ns more target.
    ht_ev_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids /\
    ht_ev_safe_area stack layout cells ends room limit pool base cap more ==>
    let body = word_sub stack (word 24) in
    let ctx = FST layout in
    let save = ht_ev_save pc ctx lb lc lh ids (ht_ev_extra more (ht_drive_saved stack ra b x y)) ns in
    let run = ht_i_state pool pc body layout classes
        (ht_ic_areas (word_sub body (word 8)) ctx cells ends room limit pool)
        base cap cells ends room limit (APPEND ht_ready_mc ht_ten_tail) save in
    ht_i_final pc body ctx run save target ==>
    ht_drive_contract T pc body ctx run save target`;;

let HT_EV_BODY = prove
 (ht_ev_body_spec,
  REWRITE_TAC[HT_EV_SAFE_ALL;HT_DRIVE_RECORDS] THEN
  MATCH_ACCEPT_TAC (SPEC `T` HT_EV_CASES));;

let ht_ev_inner_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ns.
    ht_ev_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ==>
    let body = word_sub stack (word 24) in
    let ctx = FST layout in
    let save = ht_ev_save pc ctx lb lc lh ids (ht_drive_saved stack ra b x y) ns in
    ht_drive_contract T pc body ctx
      (ht_i_state pool pc body layout classes
        (ht_ic_areas (word_sub body (word 8)) ctx cells ends room limit pool)
        base cap cells ends room limit (APPEND ht_ready_mc ht_ten_tail) save)
      save ht_beta_sequent`;;

let HT_EV_INNER = prove
 (ht_ev_inner_spec,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (INST [`\s:x86state. T`,`more:x86state->bool`;`ht_beta_sequent`,`target:term list#term`]
    (SPEC_ALL HT_EV_BODY)) THEN
  ASM_REWRITE_TAC[ht_ev_safe_area;LET_DEF;LET_END_DEF;HT_EXTRA_TRUE;ht_i_final] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HT_I_EOF THEN CONJ_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o REWRITE_RULE[ht_ev_place;ht_suite_layout;ht_sq_place;ht_place;LET_DEF;LET_END_DEF]) THEN
    MESON_TAC[];
    MATCH_MP_TAC HT_EV_MEMORY THEN REWRITE_TAC[HT_CHECK_SAVED]]);;
