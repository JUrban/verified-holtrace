(* The same typed goal, once with ordinary claims and once inferred. *)
needs "../proof/implicit.ml";;
needs "../proof/cut_examples.ml";;

let ht_implicit_compute = ht_language_compute (ht_full_clauses @
  [ht_implicit_check;ht_implicit_fold;ht_implicit_record;ht_implicit_push;
   ht_implicit_emit;ht_fixed_rule]);;

let ht_implicit_prefix = "HOLTrace 1 implicit-1\naA\nd!x\n";;

let ht_implicit_test bytes =
  ht_implicit_compute (mk_comb(`ht_implicit_check (\p. F)`,ht_cut_bytes bytes));;

let HT_IMPLICIT_EXAMPLE =
  let target = vsubst [ht_cut_target,`p:term`] `SOME([]:ht_entry list,[]:term list,p:term)` in
  ht_cut_expect target (ht_implicit_test (ht_implicit_prefix ^ "IR!\nIV!!\n"));;

let HT_IMPLICIT_EXAMPLE_SOUND = MATCH_MP HT_IMPLICIT_CHECK_SOUND HT_IMPLICIT_EXAMPLE;;

let ht_implicit_rejections =
  let reject = ht_cut_expect `NONE:(ht_entry list#term list#term)option` in
  map (fun s -> reject (ht_implicit_test (ht_implicit_prefix ^ s)))
   ["I\n";"IV!!\n";"IR!\nIS!\n";"IR!\nIT!\n";"IR!\nIE!!\n";
    "R!\nIR!\n";"IX!\n";"IR!\nt!\n";"IR!\nIC!bad\n";"IR!\nIV!!"] @
  [reject (ht_implicit_test ht_cut_source);
   reject (ht_full_compute (mk_comb(`ht_full_check (\p. F)`,
     ht_cut_bytes (ht_implicit_prefix ^ "IR!\n"))))];;
