(* Close the call with the abstraction precheck and projection. *)
needs "../outer-proof/ready_handler.ml";;

let HT_READY_SAVED = prove
 (`!pc tos layout classes code cells ends room limit pool ra b x y.
    ht_ready_handler_place pc (word_sub (word_sub tos (word 24)) (word 8)) layout classes code cells ends room limit pool ==>
    !s t. ht_protected (ht_pc_writes (word_sub (word_sub (word_sub tos (word 24)) (word 8)) (word 16)) pool) s t
    ==> ht_drive_saved tos ra b x y s ==> ht_drive_saved tos ra b x y t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ready_handler_place;ht_pass_safe;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "writes") THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_SAVED THEN USE_THEN "writes" (fun th ->
    MAP_EVERY EXISTS_TAC [hd(snd(strip_comb(concl th)));`s:x86state`]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "writes" (fun th ->
    let writes = hd(snd(strip_comb(concl th))) in
    let lemma = SPECL [writes;`word_sub (word_sub tos (word 24)) (word 8):int64`;
                      `40`;`8`;`32`] HT_CURSOR_SUB in
    MATCH_MP_TAC (REWRITE_RULE[WORD_RULE
     `word_add (word_sub (word_sub tos (word 24)) (word 8)) (word 8):int64 =
      word_sub tos (word 24)`] lemma)) THEN
  ASM_REWRITE_TAC[ARITH]);;

let ht_extended_layout = new_definition
 `ht_extended_layout a bs pc stack layout classes cells ends room limit pool code <=>
    ht_queue_boot a bs layout pc stack classes
     (ht_pc_areas (word_sub (word_sub stack (word 24)) (word 8)) (FST layout)
        cells ends room limit pool) /\
    ht_proof_place layout pc stack cells ends room limit code /\
    ht_link_place pool layout stack /\
    ht_ready_handler_place pc (word_sub (word_sub stack (word 24)) (word 8)) layout classes code
      cells ends room limit pool`;;

