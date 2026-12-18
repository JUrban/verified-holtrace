(* The loop needs the same handler contract for every prefix. Its
   extension data changes at record boundaries. *)
needs "../../proof/outer_finish.ml";;

let ht_outer_common = new_definition
 `ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal <=>
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term goal /\ ht_sg_equipped pc /\
    ht_outer_space pc stack layout cells ends room limit pool base cap lb lc lh ids root pins ptr ws axs symbols nc /\
    ht_fp_plan pins whole /\ ALL ht_pin_bounds pins /\ ht_xa_welltyped axs`;;

let ht_outer_args = ht_outer_params @ [`whole:(string#term option)list`;`goal:term`];;

let ht_outer_fields =
  [`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`;`tms:term list`];;

let HT_OUTER_HANDLER = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal env rest fresh tms tag.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal ==>
    ht_export_contract T pc (word_sub stack (word 24)) (FST layout)
      (ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag)
      (ht_outer_keep pc stack (FST layout) ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag)
      ([],goal)`,
  REWRITE_TAC[ht_outer_common] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_OUTER_INNER THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN
  ASM_REWRITE_TAC[]);;

let ht_outer_handler tag = SPECL (ht_outer_args @ ht_outer_fields @ [tag]) HT_OUTER_HANDLER;;

let ht_outer_frame_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal ==>
    let body = word_sub stack (word 24) in
    let state_ok = ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole in
    let keep = ht_drive_saved stack ra b x y in
    (!s u xs st. state_ok u xs st s ==> keep s) /\
    (!s t. ht_drive_frame body s t ==>
           (keep s ==> keep t) /\ (!u xs st. state_ok u xs st s ==> state_ok u xs st t))`;;

let HT_OUTER_FRAME = prove
 (ht_outer_frame_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN (LABEL_TAC "common") THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_outer_state] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN (X_CHOOSE_THEN `rest:(string#term option)list` STRIP_ASSUME_TAC);
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[HT_DRIVE_SAVED];ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_THEN (X_CHOOSE_THEN `rest:(string#term option)list` STRIP_ASSUME_TAC)] THEN
  USE_THEN "common" (fun c ->
    let contract = REWRITE_RULE[ht_export_contract]
      (MATCH_MP (ht_outer_handler `NONE:num option`) c) in
    let fields = GENL ht_outer_fields in
    MP_TAC(fields (CONJUNCT1 contract)) THEN
    MP_TAC(fields (CONJUNCT1(CONJUNCT2 contract)))) THENL
   [DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[ht_outer_keep;ht_ev_extra] THEN
    DISCH_THEN (fun th -> FIRST_ASSUM (fun h -> ACCEPT_TAC (CONJUNCT1(MATCH_MP th h))));
    DISCH_THEN (fun th -> FIRST_ASSUM (fun h ->
      ASSUME_TAC(GENL ht_outer_fields (CONJUNCT2(MATCH_MP (SPECL ht_outer_fields th) h))))) THEN
    DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `rest:(string#term option)list` THEN ASM_SIMP_TAC[]]);;

let HT_PIN_REMAINING = prove
 (`!pins whole env rest.
    ht_fp_plan pins whole /\ ht_fp_progress whole env rest ==> LENGTH rest < 2 EXP 64`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    MP_TAC(MATCH_MP HT_FP_LENGTH h) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_fp_plan] h)) THEN
  ASM_ARITH_TAC);;

let ht_outer_final_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    env fresh tys tms db ns pending u.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_policy_live T (tys,tms,db,ns,pending) /\ ht_drive_region u [] pc (word_sub stack (word 24)) ==>
    hoare x86
     (\s. ht_outer_call u [] 0 pc (word_sub stack (word 24)) (FST layout) 77 s /\
          ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u [] (env,fresh,tys,tms,db,ns,pending) s)
     (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc+77) /\
          read RSP s = word_sub stack (word 24) /\ ht_drive_saved stack ra b x y s /\
          ht_outer_verdict (whole,[],goal) (ht_opaque_finish (env,fresh,tys,tms,db,ns,pending)) (read RAX s))`;;

let HT_OUTER_FINAL = prove
 (ht_outer_final_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare;ht_outer_state] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "common") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `s:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `rest:(string#term option)list` STRIP_ASSUME_TAC)) THEN
  USE_THEN "common" (fun h ->
    let contract = MATCH_MP (ht_outer_handler `NONE:num option`) h in
    let args = snd(strip_comb(concl contract)) in
    let body = `word_sub stack (word 24):int64` in
    let step = SPECL ([`pc:num`;body;ht_t_ctx;el 4 args;el 5 args;`goal:term`] @
       [`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`;`root:int64`;`u:int64`] @
       striplist dest_pair ht_outer_st) HT_OUTER_EOF_ROUTE in
    MP_TAC step THEN ASSUME_TAC contract THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_common] h)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SIMP_TAC[ht_outer_keep;ht_ev_extra;ht_outer_extra;ht_outer_fixed];
      MATCH_MP_TAC HT_PIN_REMAINING THEN MAP_EVERY EXISTS_TAC
       [el 22 ht_outer_params;`whole:(string#term option)list`;`env:(string#term)list`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN HT_CALL_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC]] THEN
  GEN_TAC THEN REWRITE_TAC[ht_outer_keep;ht_ev_extra] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[ht_outer_verdict];
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `rest:(string#term option)list = []`;HT_FP_END;ht_outer_verdict;HT_FP_EXACT;UNWIND_THM1]) THEN
    REWRITE_TAC[ht_outer_verdict] THEN ASM_MESON_TAC[]]);;

let HT_OUTER_DATA = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal ==>
    ht_place layout pc (word_sub stack (word 24)) classes /\ cap < 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_common;ht_sg_layout;ht_ev_layout;ht_ev_place;
    ht_suite_layout;ht_sq_place;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `cap <= 2 EXP 61` THEN ARITH_TAC);;
