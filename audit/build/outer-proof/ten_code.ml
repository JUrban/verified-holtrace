(* At pc+8038 the T guard enters its own validator or jumps to the
   nine-rule tail. No validator assumption remains in HT_TEN_CODE. *)
needs "../outer-proof/nine_code.ml";;

let HT_TEN_LENGTH = prove
 (`LENGTH (ht_nine_program ht_ten_tail) = 14603`,
  MP_TAC HT_NINE_LENGTH THEN
  REWRITE_TAC[ht_nine_program;ht_ten_tail;LENGTH_APPEND;
    fst HT_GUARDTYPEINST_EXEC;HT_TRULE_LENGTH] THEN ARITH_TAC);;

let HT_TEN_BYTES = SPEC `ht_ten_tail` HT_SUITE_BYTES;;

let ht_ten_defs =
  [ht_ten_tail;ht_guardtypeinst_mc;ht_trule_mc;ht_tguard_mc;ht_topen_mc;
   ht_tbind_mc;ht_tranges_mc;ht_tclaim_mc] @ ht_nine_defs;;

let ht_check_ten = ht_check_section ht_nine_program ht_ten_defs `ht_ten_tail`;;
