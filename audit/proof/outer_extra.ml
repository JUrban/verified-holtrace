(* The outer state adds a fixed program, target and descriptor list,
   a checked index and a cursor. Ordinary steps preserve these fields.
   The record tag is live only between the two extension entries. *)
needs "../../proof/outer_pins.ml";;
needs "../outer-proof/opaque_origin.ml";;

needs "../../proof/axiom_handler.ml";;

let ht_xa_views = new_definition
 `ht_xa_views ctx (axs:num->int64#int16 list) s <=>
    !k. k < 3 ==> ht_sg_goal (word_add ctx (word(56+16*k))) (FST(axs k)) (SND(axs k)) s`;;

let ht_xa_safe = new_definition
 `ht_xa_safe ctx (axs:num->int64#int16 list) writes <=>
    !k. k < 3 ==> ht_sg_clear (word_add ctx (word(56+16*k))) (FST(axs k)) (SND(axs k)) writes`;;

let HT_XA_VIEWS_KEEP = prove
 (`!ctx axs writes s t.
    ht_xa_safe ctx axs writes /\ ht_protected writes s t /\ ht_xa_views ctx axs s ==>
    ht_xa_views ctx axs t`,
  REWRITE_TAC[ht_xa_safe;ht_xa_views] THEN MESON_TAC[HT_SG_KEEP]);;

let ht_outer_fixed = new_definition
 `ht_outer_fixed pc ctx root pins ptr ws axs symbols s <=>
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_sg_goal ctx ptr ws s /\ ht_xa_views ctx axs s /\ ht_pins root pins s /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = symbols`;;

let ht_outer_fixed_clear = new_definition
 `ht_outer_fixed_clear pc ctx root pins ptr ws axs writes <=>
    ALL (nonoverlapping (word(pc+15185),3578)) writes /\
    ht_sg_clear ctx ptr ws writes /\ ht_xa_safe ctx axs writes /\ ht_pins_clear root pins writes /\
    ALL (nonoverlapping (word_add ctx (word 368),8)) writes`;;

let HT_OUTER_FIXED_KEEP = prove
 (`!pc ctx root pins ptr ws axs symbols writes s t.
    ht_outer_fixed_clear pc ctx root pins ptr ws axs writes /\
    ht_protected writes s t /\ ht_outer_fixed pc ctx root pins ptr ws axs symbols s ==>
    ht_outer_fixed pc ctx root pins ptr ws axs symbols t`,
  REWRITE_TAC[ht_outer_fixed_clear;ht_outer_fixed] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[fst HT_OG_EXEC;ht_input;GSYM bytes_loaded];
    MATCH_MP_TAC HT_SG_KEEP THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_XA_VIEWS_KEEP THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_PINS_KEEP THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;
      `word_add ctx (word 368):int64`;`8`] HT_PROTECTED_WORDS) THEN
    ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[WORD_ADD_0;ARITH]]);;

let ht_outer_position = new_definition
 `ht_outer_position ctx root (env:(string#term)list) (rest:(string#term option)list) fresh s <=>
    read (memory :> bytes64 (word_add ctx (word 376))) s = ht_pin_at root (LENGTH env) /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH rest) /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = word(bitval fresh)`;;

let ht_outer_tag = new_recursive_definition option_RECURSION
 `(ht_outer_tag ctx NONE s <=> T) /\
  (ht_outer_tag ctx (SOME tag) s <=>
    read (memory :> bytes64 (word_add ctx (word 400))) s = word tag)`;;

let ht_outer_extra = new_definition
 `ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest fresh tms tag s <=>
    ht_outer_fixed pc ctx root pins ptr ws axs symbols s /\
    ht_outer_position ctx root env rest fresh s /\ ht_outer_tag ctx tag s /\
    ht_od_table symbols nc env tms s`;;

let ht_outer_clear = new_definition
 `ht_outer_clear pc ctx root pins ptr ws axs symbols nc writes <=>
    ht_outer_fixed_clear pc ctx root pins ptr ws axs writes /\
    ALL (nonoverlapping (word_add ctx (word 376),32)) writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes`;;

let HT_OUTER_FIELDS_KEEP = prove
 (`!ctx root env rest fresh tag writes s t.
    ALL (nonoverlapping (word_add ctx (word 376),32)) writes /\
    ht_protected writes s t /\ ht_outer_position ctx root env rest fresh s /\ ht_outer_tag ctx tag s ==>
    ht_outer_position ctx root env rest fresh t /\ ht_outer_tag ctx tag t`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `tag:num option` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_outer_tag;ht_outer_position] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    let same = MATCH_MP (SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;
      `word_add ctx (word 376):int64`;`32`] HT_PROTECTED_WORDS) (CONJ th h) in
    MAP_EVERY (ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV o
      REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] o C SPEC (REWRITE_RULE[ht_same_words] same))
      [`0`;`8`;`16`;`24`])) THEN ASM_REWRITE_TAC[]);;

let HT_OUTER_EXTRA_SAFE = prove
 (`!pc ctx root pins ptr ws axs symbols nc env rest fresh tms tag writes.
    ht_outer_clear pc ctx root pins ptr ws axs symbols nc writes ==>
    ht_ev_safe (ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest fresh tms tag) writes`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_clear;ht_ev_safe;ht_outer_extra] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_FIXED_KEEP THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[HT_OUTER_FIELDS_KEEP];
    ASM_MESON_TAC[HT_OUTER_FIELDS_KEEP];
    MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

let ht_outer_space = new_definition
 `ht_outer_space pc stack layout cells ends room limit pool base cap lb lc lh ids root pins ptr ws axs symbols nc <=>
    let ctx = FST layout in
    let body = word_sub stack (word 24) in
    let sp = word_sub body (word 8) in
    let sp' = word_sub sp (word 16) in
    let clear = ht_outer_clear pc ctx root pins ptr ws axs symbols nc in
    clear [(word_sub stack (word 32),32)] /\
    clear [(word_sub body (word 16),16)] /\
    clear (ht_writable layout sp) /\
    clear (ht_qwrites body ctx) /\
    clear (ht_sq_writes sp ctx base cap) /\
    clear (ht_t_writes sp ctx cells ends room limit) /\
    clear (ht_pc_writes sp' pool) /\
    clear (ht_iv_writes sp' base cap) /\
    clear [(ht_visit_area sp,3145728)] /\
    clear (ht_slash_writes sp ctx lb lc lh ids)`;;

let HT_OUTER_SPACE = prove
 (`!pc stack layout cells ends room limit pool base cap lb lc lh ids root pins ptr ws axs symbols nc
   env rest fresh tms tag.
    ht_outer_space pc stack layout cells ends room limit pool base cap lb lc lh ids root pins ptr ws axs symbols nc ==>
    ht_inner_safe stack layout cells ends room limit pool base cap lb lc lh ids
       (ht_outer_extra pc (FST layout) root pins ptr ws axs symbols nc env rest fresh tms tag)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_space;ht_inner_safe;ht_ev_safe_area;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_OUTER_EXTRA_SAFE THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ht_outer_clear;ht_outer_fixed_clear;ht_xa_safe;ht_sg_clear;ht_pins_clear;ALL;ALLPAIRS] THEN
  SIMP_TAC[GSYM ALLPAIRS_MEM;MEM]);;

let ht_outer_keep = new_definition
 `ht_outer_keep pc stack ctx ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag =
    ht_ev_extra (ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest fresh tms tag)
      (ht_drive_saved stack ra b x y)`;;

let ht_outer_run = new_definition
 `ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag =
    ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       (ht_outer_keep pc stack (FST layout) ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag))`;;

let HT_OUTER_INNER = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
    ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag goal.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term goal /\ ht_sg_equipped pc /\
    ht_outer_space pc stack layout cells ends room limit pool base cap lb lc lh ids root pins ptr ws axs symbols nc ==>
    ht_export_contract T pc (word_sub stack (word 24)) (FST layout)
      (ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag)
      (ht_outer_keep pc stack (FST layout) ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag)
      ([],goal)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_run;ht_outer_keep] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_INNER_CONTRACT THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`ptr:int64`;`ws:int16 list`] THEN
  ASM_SIMP_TAC[HT_OUTER_SPACE;ht_outer_extra;ht_outer_fixed]);;

let ht_outer_state = new_definition
 `ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
     ra b x y root pins ptr ws axs symbols nc whole a bs (env,fresh,tys,tms,db,ns,pending) s <=>
    ?rest. ht_fp_progress whole env rest /\
      ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
        ra b x y root pins ptr ws axs symbols nc env rest fresh tms NONE a bs (tys,tms,db,ns,pending) s`;;
