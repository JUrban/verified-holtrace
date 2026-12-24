needs "../../proof/reader_echo.ml";;
needs "../../proof/scale_rules.ml";;

let HT_RELATIVE_EVAL = prove
 (`ht_relative n xs <=>
    if n = 0 then T else
    ~(xs = []) /\ HD xs = 45 /\
    ht_bind (ht_read_mag (TL xs))
      (\p. SOME(ht_relative (n - 1) (SND p))) = SOME T`,
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN REWRITE_TAC[ht_relative;NOT_SUC;SUC_SUB1]);;

let ht_echo_rules =
  map SPEC_ALL ([ht_echo_gate;ht_echo_test;ht_echo_goal;ht_echo_ref;ht_local_type;
                 ht_local_term;HT_RELATIVE_EVAL] @ CONJUNCTS (SPEC_ALL ht_echo_rows))
  @ ht_goals_rules @ ht_scale_rules;;

let ht_echo_rules = ht_reader_scope (ht_index_rules @ ht_echo_rules);;
