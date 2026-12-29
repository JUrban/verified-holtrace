(* The shared export, inference, projection and claim states with the
   typed seed. Only the internal type graph starts nonempty. *)
needs "../../proof/typed_initial.ml";;
needs "../../proof/typed_eof.ml";;

let ht_td_reset = new_definition
 `ht_td_reset layout classes cells ends room limit pool base cap lb lc lh ids s <=>
    ht_ev_blank (FST layout) lb lc lh ids s /\
    ht_digits classes s /\ ht_shorts classes s /\ ht_td_blank layout classes s /\
    read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
    read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\
    read (memory :> bytes64 (word_add (FST layout) (word 184))) s = cells /\
    read (memory :> bytes64 (word_add (FST layout) (word 192))) s = word room /\
    read (memory :> bytes64 (word_add (FST layout) (word 200))) s = ends /\
    read (memory :> bytes64 (word_add (FST layout) (word 208))) s = word limit /\
    read (memory :> bytes64 ends) s = word 0 /\ ht_projection_blank pool s /\
    read (memory :> bytes64 (word_add (FST layout) (word 288))) s = base /\
    read (memory :> bytes64 (word_add (FST layout) (word 296))) s = word cap`;;

let HT_TD_INIT_READY = prove
 (`!a bs layout pc stack classes s body u.
    ht_boot a bs layout pc stack classes /\
    ht_static pc classes s /\ ht_td_blank layout classes s /\
    bs = APPEND ht_magic body /\ ht_drive_init_frame stack s u ==>
    ht_cursor layout (word_sub stack (word 24)) (word_add a (word 11)) body /\
    ht_static pc classes u /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) u = classes /\
    ht_decls layout [] [] u`,
  REWRITE_TAC[ht_boot;ht_drive_storage;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_INIT_AREAS) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_INIT_PROTECTED) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_SEED) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_KNOWN_DECLS) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
      ACCEPT_TAC (REWRITE_RULE[HT_HEADER_LENGTH] (MATCH_MP HT_CURSOR_PREFIX (CONJ th h)))));
    MATCH_MP_TAC HT_KEEP_STATIC THEN
    MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 32):int64,32)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ASM_MESON_TAC[HT_KEEP_POINTER];ASM_MESON_TAC[HT_KEEP_LAYOUT]]);;

let HT_TD_LINK_INITIAL = prove
 (`!pool layout classes s.
    ht_td_blank layout classes s /\ ht_projection_blank pool s ==> ht_linked pool layout [] [] s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_linked] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`\i:num x:type. F`;`\i:num x:term. F`] THEN
  ASM_MESON_TAC[HT_KNOWN_EMPTY;HT_KNOWN_DECLS;HT_TD_SEED;HT_PROJECTION_EMPTY]);;

let ht_td_run_start_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y more s.
    ht_ev_safe more [(word_sub stack (word 32),32)] /\ more s /\
    ht_ev_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids /\
    ht_td_reset layout classes cells ends room limit pool base cap lb lc lh ids s /\
    bytes_loaded s (word pc) (ht_exports_program ht_ten_tail) ==>
    (!body u. bs = APPEND ht_magic body /\
              ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u ==>
       ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap
          lb lc lh ids (ht_ev_extra more (ht_drive_saved stack ra b x y)))
          (word_add a (word 11)) body ht_initial u)`;;

let HT_TD_RUN_START = prove
 (ht_td_run_start_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ev_layout;ht_ev_place;ht_suite_layout;
    LET_DEF;LET_END_DEF;ht_td_reset;HT_EXPORTS_BYTES;HT_TEN_BYTES] THEN STRIP_TAC THEN
  let take name = FIRST_ASSUM (LABEL_TAC name o check (fun th ->
    fst(strip_comb(concl th)) = mk_const(name,[]))) in
  take "ht_queue_boot" THEN take "ht_i_place" THEN take "ht_link_place" THEN
  W(fun (asl,_) ->
    let boot = assoc "ht_queue_boot" asl in
    let pending = MATCH_MP HT_I_LINK_PENDING
      (CONJ (assoc "ht_i_place" asl) (assoc "ht_link_place" asl)) in
    LABEL_TAC "boot" (CONJUNCT1(REWRITE_RULE[ht_queue_boot] boot)) THEN
    LABEL_TAC "frame" (MATCH_MP HT_QUEUE_BOOT_FRAME (CONJ boot pending))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_TD_INIT_READY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_static];STRIP_TAC] THEN
  REWRITE_TAC[ht_with_exports;ht_ev_run;ht_ev_restrict;LET_DEF;LET_END_DEF;
    ht_i_state;HT_READY_PARTS] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_room_for] THEN MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(bs:byte list)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM ht_room_for];ASM_REWRITE_TAC[LENGTH_APPEND;HT_HEADER_LENGTH;LE_REFL]];
    ASM_REWRITE_TAC[ht_initial;FST;SND];
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_EV_BLANK) THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_INIT_PROTECTED) THEN
    SUBGOAL_THEN `(more:x86state->bool) u` ASSUME_TAC THENL
     [FIRST_ASSUM (fun h -> FIRST_ASSUM (fun th ->
        MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[ht_ev_safe] h) th))) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MP_TAC (INST [`\s:x86state. T`,`keep:x86state->bool`;ht_t_ctx,`ctx:int64`;
      `[]:(num list)list`,`ns:(num list)list`;`u:x86state`,`t:x86state`;
      `[(word_sub stack (word 32):int64,32)]`,`writes:(int64#num)list`]
      (SPEC_ALL HT_EV_RETAIN)) THEN
    ASM_REWRITE_TAC[ht_ev_save;ht_ev_extra;ht_initial;ht_exports_of];
    USE_THEN "frame" (fun th -> FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP (SPEC_ALL th))) ] THEN
  SUBGOAL_THEN (vsubst [ht_t_ctx,`ctx:int64`] `ht_i_blank ctx pc base cap cells ends room limit
      (APPEND ht_ready_mc ht_ten_tail) s`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_i_blank;ht_claims_blank;
      ARITH_RULE `(pc+568)+5422 = pc+5990`;ARITH_RULE `(pc+568)+6054 = pc+6622`;
      ARITH_RULE `(pc+568)+6439 = pc+7007`];ALL_TAC] THEN
  W(fun (_,w) ->
    let aux = el 3 (snd(strip_comb w)) in
    MP_TAC (INST [aux,mk_var("aux",type_of aux);
      el 2 (snd(strip_comb w)),`areas:(int64#num)list`] (SPEC_ALL HT_QUEUE_BOOT_STATE))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MP_TAC o SPEC `body:byte list`) THEN ASM_REWRITE_TAC[]] THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_link_aux] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[HT_I_INITIAL];ALL_TAC] THEN
  REWRITE_TAC[ht_initial;FST;SND] THEN MATCH_MP_TAC HT_TD_LINK_INITIAL THEN
  EXISTS_TAC `classes:int64` THEN ASM_REWRITE_TAC[]);;

let HT_TD_RESET_MEMORY = prove
 (`!layout classes cells ends room limit pool base cap lb lc lh ids s t.
    read memory t = read memory s /\
    ht_td_reset layout classes cells ends room limit pool base cap lb lc lh ids s ==>
    ht_td_reset layout classes cells ends room limit pool base cap lb lc lh ids t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_td_reset;ht_ev_blank;ht_label_fields;ht_projection_blank;
     ht_td_blank;ht_digits;ht_shorts;ht_name_fields;ht_type_fields;ht_term_fields;
     ht_td_seed_words;ht_clear_heads;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN REWRITE_TAC[]);;

let HT_TD_GOAL_MEMORY = prove
 (`!ctx ptr ws s t.
    read memory t = read memory s /\ ht_sg_goal ctx ptr ws s ==> ht_sg_goal ctx ptr ws t`,
  SUBGOAL_THEN `!ws ptr s t. read memory t = read memory s /\ ht_ex_words ptr ws s ==>
                              ht_ex_words ptr ws t` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ex_words;READ_COMPONENT_COMPOSE] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_sg_goal;READ_COMPONENT_COMPOSE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let ht_td_run_prepare_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws s t.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    ht_td_reset layout classes cells ends room limit pool base cap lb lc lh ids s /\
    bytes_loaded s (word pc) (ht_typed_base ht_ten_tail) /\
    ht_sg_goal (FST layout) ptr ws s /\ read memory t = read memory s ==>
    !body u. bs = APPEND ht_magic body /\
              ht_drive_init_frame stack t u /\ ht_drive_saved stack ra b x y u ==>
       ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
          ra b x y ptr ws (word_add a (word 11)) body ht_initial u`;;

let HT_TD_RUN_PREPARE = prove
 (ht_td_run_prepare_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_sg_layout;LET_DEF;LET_END_DEF] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_sg_layout`)) THEN
  REWRITE_TAC[ht_td_run] THEN
  let more = vsubst [ht_at_ctx,`ctx:int64`] `ht_sg_goal ctx ptr ws` in
  MATCH_MP_TAC(INST [more,`more:x86state->bool`;`t:x86state`,`s:x86state`]
    (SPEC_ALL HT_TD_RUN_START)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_SG_SAFE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_GOAL_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_RESET_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[ht_typed_base;bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_exports_program;ht_nine_program;bytes_loaded;READ_COMPONENT_COMPOSE]]);;
