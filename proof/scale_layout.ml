(* Physical requirements for the streaming stage. Spell out the layout
   without any task or vector interpretation. The three vector equalities
   removed from ht_td_config must come from the front end. *)
needs "../../proof/startup_machine.ml";;
needs "../../proof/scale_bridge.ml";;

let ht_scale_a_space = new_definition
 `ht_scale_a_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    !p q n. word_add (word_add p (word 32)) (word(32*n)) = opbase /\
       word_add (word_add q (word 64)) (word(64*n)) = bijbase /\ SUC n <= size ==>
    let ctx = FST layout in
    let writes = ht_td_a_writes stack layout p q in
    ht_outer_slot_clear pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear ctx ptr ws writes /\
    ht_td_exit_clear a bs pc stack writes /\
    ht_td_fixed_clear pc ctx root pins axs vr vectors writes /\
    ALL (nonoverlapping (word_add ctx (word 496),16)) writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes /\
    (?region:num->int64#num. ?names live scratch.
      ht_tg_a_site region names live scratch (pc+18763) (word_sub (word_sub stack (word 24)) (word 8))
         a bs classes ctx layout cells ends room limit ht_flt_policy [] ([]:type list) ([]:term list) [] root pins
         (ht_td_span a bs ind (word_add p (word 32)) (word_add q (word 64)) n) p q size)`;;

let ht_scale_config = new_definition
 `ht_scale_config a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    ht_td_space stack (FST layout) pc /\
    LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\ ALL ht_td_empty_row pins /\
    1 <= size /\ size + 2 < 2 EXP 64 /\
    ht_td_extra_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
      [(word_sub stack (word 40),40)]`;;

let ht_scale_spaces = new_definition
 `ht_scale_spaces a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    ht_scale_config a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_scale_a_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_b_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_d_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_law_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_x_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_def_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_user_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_decl_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_const_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors`;;

let ht_scale_layout = new_definition
 `ht_scale_layout a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl <=>
    ht_start_guard a bs pc stack layout ends pool lh ptr ws op root pins axs symbols nc vr vectors tybase tbl /\
    ht_scale_spaces a bs ((pc+125)+114) stack layout (word_sub (word pc) (word 515))
       cells ends room limit pool arena count lb lc lh ids ptr ws
       (word_add (word_sub (word pc) (word 515)) (word 512)) op bijbase size root pins axs symbols nc vr vectors`;;

let ht_scale_catalog = new_definition
 `ht_scale_catalog ctx op bijbase size axs symbols nc vr vectors s <=>
    read (memory :> bytes64 (word_add ctx (word 456))) s = op /\
    read (memory :> bytes64 (word_add ctx (word 480))) s = bijbase /\
    read (memory :> bytes64 (word_add ctx (word 488))) s = word size /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = symbols /\
    (!j. j <= nc ==> read (memory :> bytes64 (ht_cell symbols j)) s = word 0) /\
    ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s /\
    ht_an_cursor ctx vr (LENGTH vectors) s`;;

let ht_scale_buffers = new_definition
 `ht_scale_buffers a bs pc stack ra ctx root pins ptr ws s <=>
    bytes_loaded s (word pc) (ht_typed_program ht_ten_tail) /\
    read (memory :> bytes64 stack) s = ra /\
    ht_input s a bs /\
    read (memory :> bytes64 (word_add ctx (word 376))) s = root /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH pins) /\
    ht_pins root pins s /\ ht_sg_goal ctx ptr ws s /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 0`;;

let ht_scale_store = new_definition
 `ht_scale_store a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl s <=>
    bytes_loaded s (word_sub (word pc) (word 515)) ht_start_data /\
    bytes_loaded s (word pc) ht_startup_mc /\
    read (memory :> bytes64 (word_add (FST layout) (word 32))) s = tybase /\
    read (memory :> bytes64 (word_add (FST layout) (word 56))) s = tbl /\
    ht_scale_buffers a bs (pc+125) stack ra (FST layout) root pins ptr ws s /\
    ht_start_blank layout cells ends room limit pool arena count lb lc lh ids s /\
    ht_scale_catalog (FST layout) op bijbase size axs symbols nc vr vectors s`;;

let HT_SCALE_LAYOUT = prove
 (`!gs src qs g plan code a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl.
    ht_scale_ready gs ws axs vectors code src qs g plan /\
    ht_scale_layout a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl
    ==> ht_start_layout (ht_task_make(g,ht_flt_axioms,plan))
       a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_scale_ready] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o MATCH_MP HT_SCALE_DATA) THEN
  ASM_REWRITE_TAC[ht_scale_layout;ht_start_layout;ht_task_layout;ht_scale_spaces;
     ht_td_config;ht_scale_config;ht_scale_a_space;ht_td_a_space;ht_task_vectors]);;

let HT_SCALE_START = prove
 (`!gs src qs g plan code a bs ip r layout cells ends room limit pool arena count lb lc lh ids
       ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl u.
    ht_scale_ready gs ws axs vectors code src qs g plan /\
    ht_scale_next ip r a bs (FST layout) code u /\
    ht_scale_store a bs (ip+579) (word(r+24)) layout cells ends room limit pool arena count
       lb lc lh ids ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl u
    ==> ht_start_entry (ht_task_make(g,ht_flt_axioms,plan))
       a bs (ip+579) (word(r+24)) layout cells ends room limit pool arena count lb lc lh ids
       ra a code (FST layout) ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_scale_ready;ht_scale_next] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o MATCH_MP HT_SCALE_DATA) THEN
  SUBGOAL_THEN `LENGTH(MAP ht_anchor_words (REVERSE plan)) = LENGTH vectors` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o AP_TERM `LENGTH:(num list)list->num` o
       check (fun th -> is_eq(concl th) && fst(strip_comb(lhs(concl th))) = `ht_td_words`)) THEN
    REWRITE_TAC[HT_TD_WORDS_LENGTH] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_scale_store;ht_start_entry;ht_scale_buffers;ht_start_args;
     ht_scale_catalog;ht_start_catalog;ht_task_vectors;ht_start_pointers] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;
