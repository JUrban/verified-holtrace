(* The earlier witness already entails typing and language membership
   of its predicate. The header and parameter passes leave freshness
   of the type and constant names for the symbol tables. *)
needs "../outer-proof/aintro.ml";;
needs "../../proof/aparam.ml";;

let ht_aj_fact = new_definition
 `ht_aj_fact policy ds tys tms db bs u j ty p name absn repn vs <=>
    ht_ai_fact policy ds tys tms db bs u j ty p (CONS name (CONS absn (CONS repn vs))) /\
    ht_parameters vs p /\ ht_closed_rhs p`;;

let ht_aj_fresh = new_definition
 `ht_aj_fresh ds name absn repn <=>
    ht_operator_fresh ds name (ht_new_index ds name) /\
    ht_symbol_fresh ds absn /\ ht_symbol_fresh ds repn /\ ~(absn = repn)`;;

let HT_AJ_PREDICATE = prove
 (`!policy ds name k absn repn vs p.
    ht_inhabited policy ds (HSubset name k absn repn vs p) ==>
    ht_in_language ds p /\ ht_wt p`,
  REWRITE_TAC[ht_inhabited] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_XPROOF_FORMED) THEN
  REWRITE_TAC[ALL;ht_in_language;GSYM HT_HAS_TYPE;ht_wt] THEN MESON_TAC[]);;

let HT_AJ_EXTEND = prove
 (`!policy ds tys tms db bs u j ty p name absn repn vs.
    ht_theory policy ds /\ ht_aj_fact policy ds tys tms db bs u j ty p name absn repn vs /\
    ht_aj_fresh ds name absn repn ==>
    let d = HSubset name (ht_new_index ds name) absn repn vs p in
    ht_theory policy (CONS d ds) /\
    ?h. ht_full_subset ds tys tms (LENGTH db) (MAP val bs) = SOME(d,h) /\ ht_subset_test ds db h d`,
  REWRITE_TAC[ht_aj_fact;ht_ai_fact;CONS_11;LET_DEF;LET_END_DEF;ht_aj_fresh;ht_theory] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_PREDICATE) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_AS_DECLARE THEN EXISTS_TAC `ty:type` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_parameters]) THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[]]);;

let HT_AJ_SUFFIX = prove
 (`!name absn repn vs a xs buf s.
    ht_ds_rows a xs (CONS name (CONS absn (CONS repn vs))) buf s ==>
    ?pre rest. xs = APPEND pre rest /\
      ht_ds_rows (word_add a (word(LENGTH pre))) rest vs (word_add buf (word 48)) s`,
  REWRITE_TAC[ht_ds_rows] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
    [`APPEND (bs:byte list) (CONS (word 93) (APPEND bs' (CONS (word 93) (APPEND bs'' [word 93]))))`;
     `zs'':byte list`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `16+16+16=48`]) THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;LENGTH_APPEND;LENGTH;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    ARITH_RULE `16+16+16=48`;ARITH_RULE `x + SUC (y + SUC (z + SUC 0)) = SUC x + SUC y + SUC z`]);;
