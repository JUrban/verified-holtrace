(* DEDUCT_ANTISYM_RULE with opposite deletion and alpha comparison. *)
needs "../outer-proof/guard.ml";;

let ht_guarddeduct_mc = define_assert_from_elf "ht_guarddeduct_mc" "../guarddeduct.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x5a;0x0f;0x85;0x6e;0x02;
   0x00;0x00]);;

let HT_GUARDDEDUCT_EXEC = X86_MK_EXEC_RULE ht_guarddeduct_mc;;

let HT_DEDUCT_GUARD = prove
 (`ht_guard ht_guarddeduct_mc 90 622`,ht_guard_tac HT_GUARDDEDUCT_EXEC 90);;

let ht_deduct_mc = new_definition
 `ht_deduct_mc = APPEND ht_guarddeduct_mc
     (APPEND (APPEND ht_triple_mc ht_match_equation_mc) ht_sets_mc)`;;

let HT_DEDUCT_VALIDATOR = prove
 (`ht_cached_validator ht_deduct_mc 90`,
  REWRITE_TAC[ht_deduct_mc] THEN MATCH_MP_TAC HT_GUARD_BINARY THEN
  EXISTS_TAC `622` THEN REWRITE_TAC[HT_DEDUCT_GUARD;HT_DEDUCT_CHECK;ht_binary_tag]);;

let HT_DEDUCT_SKIP = prove
 (`!t. ~(word t:int64 = word 90) ==> ht_skip_validator ht_deduct_mc t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_deduct_mc] THEN MATCH_MP_TAC HT_GUARD_SKIP THEN
  MAP_EVERY EXISTS_TAC [`90`;`622`] THEN ASM_REWRITE_TAC[HT_DEDUCT_GUARD;LENGTH_APPEND;
    fst HT_TRIPLE_EXEC;HT_MATCH_EQUATION_LENGTH;HT_SETS_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
