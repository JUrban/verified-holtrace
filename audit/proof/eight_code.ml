(* The complete substitution-free validator table and executable. *)
needs "../../proof/ready_sound.ml";;
needs "../../proof/abs_rule.ml";;
needs "../../proof/seven_code.ml";;

let ht_extended_program = new_definition
 `ht_extended_program tail = APPEND ht_drive_mc (APPEND ht_dispatch_mc
      (APPEND ht_fixed_mc (APPEND ht_claims_mc
         (APPEND ht_target_mc (APPEND ht_ready_mc tail)))))`;;

let HT_EXTENDED_PROGRAM_LENGTH = prove
 (`!tail. LENGTH (ht_extended_program tail) = 7470 + LENGTH tail`,
  REWRITE_TAC[ht_extended_program;LENGTH_APPEND;HT_READY_LENGTH;fst HT_DRIVE_EXEC;
    fst HT_DISPATCH_EXEC;fst HT_FIXED_EXEC;fst HT_CLAIMS_EXEC;fst HT_TARGET_EXEC] THEN
  ARITH_TAC);;

let HT_EXTENDED_PROGRAM_BYTES = prove
 (`!pc tail s. bytes_loaded s (word pc) (ht_extended_program tail) <=>
          bytes_loaded s (word pc) ht_drive_mc /\
          bytes_loaded s (word(pc+229)) ht_dispatch_mc /\
          bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
          bytes_loaded s (word(pc+5422)) ht_claims_mc /\
          bytes_loaded s (word(pc+6054)) ht_target_mc /\
          bytes_loaded s (word(pc+6439)) (APPEND ht_ready_mc tail)`,
  REWRITE_TAC[ht_extended_program;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_DRIVE_EXEC;fst HT_DISPATCH_EXEC;fst HT_FIXED_EXEC;fst HT_CLAIMS_EXEC;
    fst HT_TARGET_EXEC;HT_READY_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_extended_program_layout = new_definition
 `ht_extended_program_layout tail a bs pc stack layout classes cells ends room limit pool <=>
    ht_extended_layout a bs pc stack layout classes cells ends room limit pool (APPEND ht_ready_mc tail)`;;

let ht_extended_program_entry = new_definition
 `ht_extended_program_entry tail a bs pc stack ra b x y layout classes cells ends room limit pool s <=>
    bytes_loaded s (word pc) (ht_extended_program tail) /\ read RIP s = word pc /\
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
    read (memory :> bytes64 ends) s = word 0 /\ ht_projection_blank pool s`;;

let HT_EXTENDED_PROGRAM_CODE = prove
 (`!tail. (!k. k < 256 ==> ht_permitted_validator tail k) ==>
    !bs a pc stack ra b x y layout classes cells ends room limit pool.
    ht_extended_program_layout tail a bs pc stack layout classes cells ends room limit pool ==>
    hoare x86
      (ht_extended_program_entry tail a bs pc stack ra b x y layout classes cells ends room limit pool)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_extended_program_layout] THEN DISCH_TAC THEN
  MP_TAC (INST [`APPEND ht_ready_mc tail`,`code:byte list`] (SPEC_ALL HT_EXTENDED_SOUND)) THEN ASM_REWRITE_TAC[hoare] THEN
  DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN
  REWRITE_TAC[ht_extended_program_entry;HT_EXTENDED_PROGRAM_BYTES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ht_drive_begin;ht_static;ht_claims_blank]);;

let ht_eight_tail = new_definition
 `ht_eight_tail = APPEND ht_absrule_mc ht_seven_tail`;;

let HT_EIGHT_TAIL = prove
 (`!k. k < 256 ==> ht_permitted_validator ht_eight_tail k`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_eight_tail] THEN
  ASM_CASES_TAC `k = 70` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PERMITTED_EXTEND THEN REWRITE_TAC[HT_ABS_VALIDATOR];
    MATCH_MP_TAC HT_PERMITTED_SKIP THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_ABS_SKIP THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_PERMITTED_LIFT THEN ASM_SIMP_TAC[HT_SEVEN_TAIL]]]);;

let HT_EIGHT_CODE =
  MATCH_MP (SPEC `ht_eight_tail` HT_EXTENDED_PROGRAM_CODE) HT_EIGHT_TAIL;;

let HT_EIGHT_LENGTH = prove
 (`LENGTH (ht_extended_program ht_eight_tail) = 12055`,
  MP_TAC HT_SEVEN_LENGTH THEN REWRITE_TAC[HT_PROGRAM_LENGTH;HT_EXTENDED_PROGRAM_LENGTH;
     ht_eight_tail;ht_absrule_mc;LENGTH_APPEND;fst HT_GUARDABS_EXEC;HT_ABSBODY_LENGTH] THEN
  ARITH_TAC);;

let ht_eight_defs =
  [ht_eight_tail;ht_ready_mc;ht_free_mc;ht_visit_mc;ht_absopen_mc;
   ht_absrule_mc;ht_guardabs_mc;ht_absbody_mc;ht_absload_mc;ht_absequal_mc;ht_absmatch_mc;
   ht_abssets_mc;ht_setone_mc] @ ht_seven_defs;;

let ht_check_eight = ht_check_section ht_extended_program ht_eight_defs `ht_eight_tail`;;
