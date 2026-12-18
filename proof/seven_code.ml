(* The seven-rule specialization. *)
needs "../../proof/program.ml";;
needs "../../proof/mkcomb.ml";;

let ht_seven_tail = new_definition
 `ht_seven_tail = APPEND ht_trans_rule_mc (APPEND ht_mkcomb_rule_mc ht_inference_tail)`;;

let HT_SEVEN_TAIL = prove
 (`!k. k < 256 ==> ht_cached_validator ht_seven_tail k`,
  REWRITE_TAC[ht_seven_tail] THEN
  MATCH_MP_TAC (SPECL [`ht_trans_rule_mc`;`APPEND ht_mkcomb_rule_mc ht_inference_tail`;`86`]
    HT_ADD_VALIDATOR) THEN REWRITE_TAC[ARITH;HT_TRANS_VALIDATOR;HT_TRANS_SKIP] THEN
  MATCH_MP_TAC (SPECL [`ht_mkcomb_rule_mc`;`ht_inference_tail`;`69`] HT_ADD_VALIDATOR) THEN
  REWRITE_TAC[ARITH;HT_MKCOMB_VALIDATOR;HT_MKCOMB_SKIP;HT_INFERENCE_TAIL]);;

let HT_SEVEN_CODE = MATCH_MP (SPEC `ht_seven_tail` HT_PROGRAM_CODE) HT_SEVEN_TAIL;;

let HT_SEVEN_LENGTH = prove
 (`LENGTH (ht_program ht_seven_tail) = 11100`,
  REWRITE_TAC[HT_PROGRAM_LENGTH;ht_seven_tail;ht_trans_rule_mc;ht_mkcomb_rule_mc;
    fst HT_GUARDTRANS_EXEC;fst HT_GUARDMKCOMB_EXEC;fst HT_MKCOMB_EXEC;fst HT_TRANS_EXEC;
    HT_EQUATIONS_LENGTH;ht_inference_tail;ht_cached_tail_mc;ht_unary_validator_mc;
    ht_eqmp_mc;ht_deduct_mc;ht_eqmp_body;HT_MATCH_EQUATION_LENGTH;HT_SETS_LENGTH;
    fst HT_GUARDEQMP_EXEC;fst HT_GUARDDEDUCT_EXEC;fst HT_TRIPLE_EXEC;fst HT_ORIENT_EXEC;
    LENGTH_APPEND;fst HT_REFL_EXEC;fst HT_ASSUME_EXEC;fst HT_RB_EXEC;fst HT_DENY_EXEC] THEN
  CONV_TAC NUM_REDUCE_CONV);;


let ht_seven_defs =
  [ht_seven_tail;ht_trans_rule_mc;ht_mkcomb_rule_mc;ht_guardtrans_mc;ht_guardmkcomb_mc;
   ht_trans_mc;ht_mkcomb_mc;ht_equations_mc;ht_holdclaim_mc;ht_holdleft_mc];;

let ht_check_seven = ht_check_program ht_seven_defs `ht_seven_tail`;;
