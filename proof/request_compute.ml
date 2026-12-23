(* A proof-producing evaluator. Bytes are data, never OCaml source.
   Compute produces an equality theorem for the literal byte strings. *)
needs "../proof/two_files.ml";;
needs "../proof/full_compute.ml";;
needs "../proof/projected.ml";;

(* Model leaves the spelling of fresh binders unspecified. For S and T
   reduce the equivalent projected comparison, including the hypotheses. *)
let HT_REQUEST_EMIT = prove
 (`!k q hs p. ht_emit_claim k q (set_of_list hs) p <=>
    ALL (\t. ht_wt t /\ typeof t = Bool) (CONS q k) /\
    ht_unique_hyps k /\ p = ht_localize q [] /\
    ALL (\x. MEM x (ht_local_list k)) hs /\ ALL (\x. MEM x hs) (ht_local_list k)`,
  REWRITE_TAC[ht_emit_claim;HT_LOCAL_UNIQUE;ht_image;EXTENSION;IN_SET_OF_LIST;GSYM ALL_MEM] THEN
  MESON_TAC[]);;

let HT_REQUEST_GET = prove
 (`!db i f. (?a l. ht_get db i a l /\ f a l) <=>
     i < LENGTH db /\ f (FST (EL i db)) (SND (EL i db))`,
  REWRITE_TAC[ht_get] THEN REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC
      [`FST(EL i (db:(term list#term)list))`;`SND(EL i (db:(term list#term)list))`] THEN
    ASM_REWRITE_TAC[]]);;

let ht_request_substitutions = map
   (REWRITE_RULE[ht_projected;HT_REQUEST_GET;HT_REQUEST_EMIT] o SYM o
     (fun r -> SPECL [r;`db:(term list#term)list`;`k:term list`;`q:term`] HT_PROJECTED))
   [`HInst i sub`;`HType i tys`];;

let ht_requests_compute =
  let neq name = CONJUNCTS (distinctness name) in
  let both name = neq name @ map (CONV_RULE (RAND_CONV SYM_CONV) o SPEC_ALL) (neq name) in
  let basis = ht_language_compute [ht_axiom_basis;ht_axiom_names;ht_flt_plan] `ht_axiom_basis` in
  ht_language_compute (ht_full_clauses @ ht_request_substitutions @
   both "ht_local" @ both "ht_local_ref" @
   [ht_check_goals;ht_check_requests;ht_confirm;ht_read_spec;ht_spec_fold;ht_spec_end;
    ht_spec_step;ht_ask;ht_file_record;ht_before_record;ht_unpublish;
    ht_flt_policy;ht_flt_axioms;basis;ht_axiom_names;ht_axiom_key;ht_standard_meanings;
    ht_file_series;ht_file_add;ht_file_pass;ht_file_end;ht_exports;
    ht_cut_record;ht_cut_key;ht_cut_merge;ht_cut_insert;ht_cut_grants;
    ht_file_key;ht_after_keys;ht_find_key;ht_compare_names;ht_overlap;ht_shared;
    ht_generated;ht_counter;ht_counter_swaps;ht_make_swaps;ht_swaps;ht_entry_vars;
    ht_retype_entry;ht_retype_tm;ht_retype;ht_answers;ht_discharge;ht_goal_sub;
    ht_local_INJ;ht_local_ref_INJ;ht_encode_sub;ht_encode_type;ht_linst;
    ht_localize;ht_find_ref;ht_next_ref;ht_vinst;ht_inst_ref;
    ht_local_list;ht_lreplace;ht_lreplace_ref;ht_limage]);;

let ht_request_bytes s =
  mk_list(List.init (String.length s) (fun i -> mk_small_numeral(Char.code s.[i])),`:num`);;

let ht_request_run goals proofs =
  let g = ht_request_bytes goals and bs = map ht_request_bytes proofs in
  ht_requests_compute (match bs with
    | [b] -> list_mk_comb(`ht_check_goals`,[g;b])
    | _ -> list_mk_comb(`ht_check_requests`,[g;mk_list(bs,`:num list`)]));;

let ht_request_prove th =
  let f = fst(strip_comb(lhs(concl th))) in
  MATCH_MP (if f = `ht_check_goals` then HT_CHECK_GOALS else HT_CHECK_REQUESTS) th;;
