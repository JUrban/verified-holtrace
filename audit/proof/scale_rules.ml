(* The request VM has multiplication by 32 and addition. Each input
   byte fits comfortably in the scalar range throughout this expression. *)
needs "../../proof/scale_gate.ml";;
needs "../../proof/rq_link.ml";;

let HT_SCALE_OCTET = prove
 (`256 * n = let x = 32 * n in let y = x+x in let z = y+y in z+z`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ARITH_TAC);;

let ht_scale_rules =
  let rec clauses th =
    let th = SPEC_ALL th in
    if is_conj(concl th) then flat (map clauses (CONJUNCTS th))
    else if is_eq(concl th) then [th]
    else [EQT_INTRO th] in
  flat(map clauses
    [ht_scale_gate;ht_scale_test;ht_scale_vectors;ht_scale_choose;ht_scale_guard;
     REWRITE_RULE[HT_SCALE_OCTET] ht_scale_unpack;REVERSE;ht_anchor_named;
     ht_anchor_words;ht_anchor_fact;ht_expected_term;ht_expected_type;ht_expected_name])
  @ rq_source_rules;;
