(* The shared queue, projection, claim and return paths work with any
   validator satisfying ht_suite. Only concrete layout conditions are
   required by the specializations below. *)
needs "../outer-proof/inst_close.ml";;

let HT_IC_SAVED = prove
 (`!pc stack layout classes code writes ra b x y.
    ht_ic_safe pc (word_sub (word_sub stack (word 24)) (word 8)) layout classes code writes ==>
    !s t. ht_protected writes s t ==> ht_drive_saved stack ra b x y s ==> ht_drive_saved stack ra b x y t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ic_safe;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN
  let lemma = SPECL [`writes:(int64#num)list`;`word_sub (word_sub stack (word 24)) (word 8):int64`;
                      `40`;`8`;`32`] HT_CURSOR_SUB in
  MATCH_MP_TAC (REWRITE_RULE[WORD_RULE
     `word_add (word_sub (word_sub stack (word 24)) (word 8)) (word 8):int64 =
      word_sub stack (word 24)`] lemma) THEN
  ASM_REWRITE_TAC[ARITH]);;

let ht_suite_layout = new_definition
 `ht_suite_layout tail a bs pc stack layout classes cells ends room limit pool base cap <=>
    let code = APPEND ht_ready_mc tail in
    let body = word_sub stack (word 24) in
    let sp = word_sub body (word 8) in
    ht_queue_boot a bs layout pc stack classes
      (ht_i_areas (FST layout) base cap
        (ht_ic_areas sp (FST layout) cells ends room limit pool)) /\
    ht_i_place layout pc stack base cap cells ends room limit code /\
    ht_link_place pool layout stack /\
    ht_sq_place pool layout pc body classes base cap cells ends room limit code /\
    ht_ic_shared pc sp layout classes code cells ends room limit base cap pool`;;

let ht_nine_program = new_definition
 `ht_nine_program tail = APPEND ht_drive_mc (APPEND ht_dispatch_mc
      (APPEND ht_fixed_mc (APPEND ht_sub_mc (APPEND ht_claims_mc
         (APPEND ht_target_mc (APPEND ht_ready_mc tail))))))`;;

let HT_SUITE_BYTES = prove
 (`!tail pc s. bytes_loaded s (word pc) (ht_nine_program tail) <=>
          bytes_loaded s (word pc) ht_drive_mc /\
          bytes_loaded s (word(pc+229)) ht_dispatch_mc /\
          bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
          bytes_loaded s (word(pc+5422)) ht_sub_mc /\
          bytes_loaded s (word(pc+5990)) ht_claims_mc /\
          bytes_loaded s (word(pc+6622)) ht_target_mc /\
          bytes_loaded s (word(pc+7007)) (APPEND ht_ready_mc tail)`,
  REWRITE_TAC[ht_nine_program;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_DRIVE_EXEC;fst HT_DISPATCH_EXEC;fst HT_FIXED_EXEC;fst HT_SUB_EXEC;
    fst HT_CLAIMS_EXEC;fst HT_TARGET_EXEC;HT_READY_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_suite_entry = new_definition
 `ht_suite_entry tail a bs pc stack ra b x y layout classes cells ends room limit pool base cap s <=>
    bytes_loaded s (word pc) (ht_nine_program tail) /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = b /\ read R12 s = x /\ read R13 s = y /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = FST layout /\
    ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\ ht_blank layout classes s /\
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

let ht_suite_code_spec =
 `!tail bs a pc stack ra b x y layout classes cells ends room limit pool base cap.
    ht_suite_layout tail a bs pc stack layout classes cells ends room limit pool base cap /\
    ht_suite tail (pc+8038)
      (word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 16))
      base cap layout pool cells ends room limit ==>
    hoare x86
      (ht_suite_entry tail a bs pc stack ra b x y layout classes cells ends room limit pool base cap)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`;;

let HT_NINE_LENGTH = prove
 (`LENGTH (ht_nine_program ht_nine_tail) = 13447`,
  MP_TAC HT_EIGHT_LENGTH THEN
  REWRITE_TAC[HT_EXTENDED_PROGRAM_LENGTH;ht_nine_program;ht_nine_tail;LENGTH_APPEND;
    fst HT_DRIVE_EXEC;fst HT_DISPATCH_EXEC;fst HT_FIXED_EXEC;fst HT_SUB_EXEC;
    fst HT_CLAIMS_EXEC;fst HT_TARGET_EXEC;HT_READY_LENGTH;fst HT_GUARDINST_EXEC;
    HT_SRULE_LENGTH] THEN ARITH_TAC);;

let ht_nine_defs =
  [ht_nine_tail;ht_sub_mc;ht_guardinst_mc;ht_srule_mc;ht_sguard_mc;
   ht_sopen_mc;ht_sbind_mc;ht_sranges_mc;ht_sclaim_mc] @ ht_eight_defs;;

let ht_check_nine = ht_check_section ht_nine_program ht_nine_defs `ht_nine_tail`;;
