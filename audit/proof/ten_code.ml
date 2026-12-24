(* At pc+8038 the T guard enters its own validator or jumps to the
   nine-rule tail. No validator assumption remains in HT_TEN_CODE. *)
needs "../../proof/nine_code.ml";;

let HT_TEN_LENGTH = prove
 (`LENGTH (ht_nine_program ht_ten_tail) = 14603`,
  MP_TAC HT_NINE_LENGTH THEN
  REWRITE_TAC[ht_nine_program;ht_ten_tail;LENGTH_APPEND;
    fst HT_GUARDTYPEINST_EXEC;HT_TRULE_LENGTH] THEN ARITH_TAC);;

let HT_TEN_BYTES = SPEC `ht_ten_tail` HT_SUITE_BYTES;;

let ht_ten_layout = new_definition
 `ht_ten_layout a bs pc stack layout classes cells ends room limit pool base cap <=>
    ht_suite_layout ht_ten_tail a bs pc stack layout classes cells ends room limit pool base cap /\
    ht_ten_space (pc+8038)
      (word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 16))
      base cap layout pool cells ends room limit`;;

let ht_ten_entry = new_definition
 `ht_ten_entry = ht_suite_entry ht_ten_tail`;;

let ht_ten_code_spec =
 `!bs a pc stack ra b x y layout classes cells ends room limit pool base cap.
    ht_ten_layout a bs pc stack layout classes cells ends room limit pool base cap ==>
    hoare x86
      (ht_ten_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`;;

let HT_TEN_CODE = prove
 (ht_ten_code_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ten_layout;ht_ten_entry] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_SUITE_CODE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SUITE_TEN THEN ASM_REWRITE_TAC[]);;

let ht_ten_defs =
  [ht_ten_tail;ht_guardtypeinst_mc;ht_trule_mc;ht_tguard_mc;ht_topen_mc;
   ht_tbind_mc;ht_tranges_mc;ht_tclaim_mc] @ ht_nine_defs;;

let ht_check_ten = ht_check_section ht_nine_program ht_ten_defs `ht_ten_tail`;;
