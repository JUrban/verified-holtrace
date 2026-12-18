(* The caller supplies the labels arena and zeroed hash heads.
   No theorem slot or label from a previous run can be imported. *)
needs "../../proof/export_contract.ml";;

let ht_exports_program = new_definition
 `ht_exports_program tail = APPEND (ht_nine_program tail)
    (APPEND ht_exportgate_mc ht_slash_mc)`;;

let HT_EXPORTS_LENGTH = prove
 (`LENGTH (ht_exports_program ht_ten_tail) = 15185`,
  REWRITE_TAC[ht_exports_program;LENGTH_APPEND;HT_TEN_LENGTH;
    fst HT_EXPORTGATE_EXEC;fst HT_SLASH_EXEC] THEN ARITH_TAC);;

let HT_EXPORTS_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) (ht_exports_program ht_ten_tail) <=>
     bytes_loaded s (word pc) (ht_nine_program ht_ten_tail) /\
     bytes_loaded s (word(pc+14603)) ht_exportgate_mc /\
     bytes_loaded s (word(pc+14613)) ht_slash_mc`,
  REWRITE_TAC[ht_exports_program;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    HT_TEN_LENGTH;fst HT_EXPORTGATE_EXEC;ARITH]);;

let ht_ev_blank = new_definition
 `ht_ev_blank ctx lb lc lh ids s <=>
    ht_label_fields ctx lb lc lh ids s /\ ht_clear_heads lh s /\
    read (memory :> bytes64 (word_add ctx (word 320))) s = word 0`;;

let HT_EV_BLANK = prove
 (`!ctx lb lc lh ids s. ht_ev_blank ctx lb lc lh ids s ==> ht_labels ctx lb lc lh ids [] s`,
  REWRITE_TAC[ht_ev_blank;ht_labels] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`\i:num x:string. F`;`[]:int64 list`] THEN
  ASM_REWRITE_TAC[HT_GRAPH_EMPTY;HT_DICTIONARY_EMPTY;GSYM ht_clear_heads;ht_marked;MEM;LENGTH]);;

let ht_ev_start_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y more s.
    ht_ev_safe more [(word_sub stack (word 32),32)] /\ more s /\
    ht_ev_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids /\
    ht_suite_entry ht_ten_tail a bs pc stack ra b x y layout classes cells ends room limit pool base cap s /\
    bytes_loaded s (word(pc+14603)) ht_exportgate_mc /\
    bytes_loaded s (word(pc+14613)) ht_slash_mc /\
    ht_ev_blank (FST layout) lb lc lh ids s ==>
    ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
    (!body u. bs = APPEND ht_magic body /\
              ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u ==>
       ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap
          lb lc lh ids (ht_ev_extra more (ht_drive_saved stack ra b x y)))
          (word_add a (word 11)) body ht_initial u)`;;


let HT_EV_START = prove
 (ht_ev_start_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ev_layout;ht_ev_place;ht_suite_layout;
    LET_DEF;LET_END_DEF;ht_suite_entry;HT_TEN_BYTES] THEN STRIP_TAC THEN
  let take name = FIRST_ASSUM (LABEL_TAC name o check (fun th ->
    fst(strip_comb(concl th)) = mk_const(name,[]))) in
  take "ht_queue_boot" THEN take "ht_i_place" THEN take "ht_link_place" THEN
  W(fun (asl,_) ->
    let boot = assoc "ht_queue_boot" asl in
    let pending = MATCH_MP HT_I_LINK_PENDING
      (CONJ (assoc "ht_i_place" asl) (assoc "ht_link_place" asl)) in
    LABEL_TAC "boot" (CONJUNCT1(REWRITE_RULE[ht_queue_boot] boot)) THEN
    LABEL_TAC "frame" (MATCH_MP HT_QUEUE_BOOT_FRAME (CONJ boot pending))) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[ht_drive_begin];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_INIT_READY) THEN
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
  REWRITE_TAC[ht_initial;FST;SND] THEN MATCH_MP_TAC HT_LINK_INITIAL THEN
  EXISTS_TAC `classes:int64` THEN ASM_REWRITE_TAC[]);;

let ht_ev_init_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y s.
    ht_ev_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids /\
    ht_suite_entry ht_ten_tail a bs pc stack ra b x y layout classes cells ends room limit pool base cap s /\
    bytes_loaded s (word(pc+14603)) ht_exportgate_mc /\
    bytes_loaded s (word(pc+14613)) ht_slash_mc /\
    ht_ev_blank (FST layout) lb lc lh ids s ==>
    ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
    (!body u. bs = APPEND ht_magic body /\
              ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u ==>
       ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap
          lb lc lh ids (ht_drive_saved stack ra b x y))
          (word_add a (word 11)) body ht_initial u)`;;


let HT_EV_INIT = prove
 (ht_ev_init_spec,
  REPEAT GEN_TAC THEN MP_TAC (INST [`\s:x86state. T`,`more:x86state->bool`] (SPEC_ALL HT_EV_START)) THEN
  REWRITE_TAC[HT_EXTRA_TRUE]);;
