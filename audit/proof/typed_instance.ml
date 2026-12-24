(* The only behavioral premise is now the record handlers. The loop
   invariant is fixed, including the directory, declaration vectors
   and manifest. Entry uses concrete memory and register predicates. *)
needs "../../proof/typed_book.ml";;

let ht_td_active = new_definition
 `ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors =
    ht_td_state job pc stack (FST layout)
      (ht_outer_active a bs (ht_td_run pc stack layout classes cells ends room limit pool base cap
         lb lc lh ids ra b x y ptr ws))
      (ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors)`;;

let ht_td_config = new_definition
 `ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    ht_td_space stack (FST layout) pc /\ MAP val ws = ht_expected_term (ht_task_goal job) /\
    LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\ ALL ht_td_empty_row pins /\
    1 <= size /\ size + 2 < 2 EXP 64 /\
    ht_xa_vectors axs = MAP ht_expected_term (ht_task_axioms job) /\
    ht_td_words vectors = (ht_task_vectors job) /\
    ht_td_extra_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
      [(word_sub stack (word 40),40)]`;;

let ht_task_startup = new_definition
 `ht_task_startup job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors s <=>
    ht_td_entry a bs pc stack ra b x y (FST layout) root pins s /\
    ht_td_reset layout classes cells ends room limit pool base cap lb lc lh ids s /\
    ht_sg_goal (FST layout) ptr ws s /\
    read (memory :> bytes64 (word_add (FST layout) (word 392))) s = word 0 /\
    ht_td_clean job (FST layout) ind opbase bijbase size axs symbols nc vr vectors s`;;

let ht_td_conditional_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_handlers job (pc+114) (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y)
    ==> hoare x86
      (ht_task_startup job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_task_check job (MAP val bs) = SOME ds /\ ht_task_result job (MAP ht_translate ds)))`;;

let ht_td_instance_proof spec handlers theorem = prove
 (spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_config;ht_td_active] THEN STRIP_TAC THEN
  let gate = SPEC_ALL theorem in
  let extra = find (fun t -> fst(dest_var t) = "extra") (frees(concl gate)) in
  FIRST_ASSUM (fun h ->
    let args = snd(strip_comb(concl h)) in
    if length args = 6 && fst(strip_comb(concl h)) = handlers then
      MP_TAC(INST [rand(el 4 args),extra] gate)
    else failwith "handlers") THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[hoare]] THEN
  DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN REWRITE_TAC[ht_task_startup] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_td_clean;ht_an_cursor] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_td_clean`)) THEN ASM_REWRITE_TAC[ht_td_flags];
    DISCH_TAC THEN REWRITE_TAC[ht_td_guard] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC HT_TD_EXTRA_KEEP THEN MAP_EVERY EXISTS_TAC
      [`s:x86state`;`[(word_sub stack (word 40):int64,40)]`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_reset]) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_td_entry;HT_TYPED_BYTES] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_td_entry`)) THEN
    MATCH_MP_TAC HT_TD_EXTRA_START THEN EXISTS_TAC `classes:int64` THEN ASM_REWRITE_TAC[]]);;

let HT_TD_CONDITIONAL = ht_td_instance_proof ht_td_conditional_spec `ht_td_handlers` HT_TD_GATE;;
