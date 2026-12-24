(* Executable equations for the request image. Only kernel theorems
   are used here. In particular S and T never select a fresh name. *)
needs "../../proof/rq_data.ml";;

(* Evaluate the suffix once. In particular, expanding both HD and TL
   of ht_brackets cs separately doubles the work at each name byte.
   The compiled LET calls its specialized body with the computed value. *)
let RQ_BRACKETS = prove
 (`ht_brackets (CONS c cs) =
     let rest = ht_brackets cs in
     if c = 93 then CONS [] rest else CONS (CONS c (HD rest)) (TL rest)`,
  REWRITE_TAC[ht_brackets;LET_DEF;LET_END_DEF]);;

let RQ_AFTER_KEYS = prove
 (`ht_after_keys (CONS h t) =
     let bound = ht_after_keys t in
     let k = FST(SND h) in if k < bound then bound else SUC k`,
  REWRITE_TAC[ht_after_keys;LET_DEF;LET_END_DEF]);;

let RQ_DISCHARGE = prove
 (`!p q. ht_discharge p q <=>
   let f = ht_swaps (ht_make_swaps (ht_tmvars q) (ht_tmvars p)) in
   ht_linst (MAP (\x. Tyvar (f x),Tyvar x) (ht_tmvars q)) (ht_localize q []) = ht_localize p []`,
  REWRITE_TAC[ht_discharge;ht_goal_sub;ht_encode_sub;LET_DEF;LET_END_DEF;
              GSYM MAP_o;o_DEF;FST;SND;ht_encode_type]);;

let RQ_SHORTCUTS =
 [TAUT `(p /\ q) <=> if p then q else F`;
  TAUT `(p \/ q) <=> if p then T else q`;
  TAUT `(p ==> q) <=> if p then q else T`;
  TAUT `~p <=> if p then F else T`;
  ARITH_RULE `m <= n <=> ~(n < m)`;
  ARITH_RULE `SUC n = n + 1`];;

(* Specialize the generic eight-rule equation ahead of time, so that
   there is no fallback to Model's abstract substitution functions. *)
let rq_eight =
  let rules = [`HRefl t`;`HAssume t`;`HBeta t`;`HTrans i j`;`HComb i j`;
               `HAbs t i`;`HEqmp i j`;`HDeduct i j`] in
  map (fun r -> INST [r,`r:ht_rule`] (SPEC_ALL ht_set_step)) rules;;

let rq_source_rules =
  let basis = ht_language_compute [ht_axiom_basis;ht_axiom_names;ht_flt_plan] `ht_axiom_basis` in
  let rec equations th =
    let th = SPEC_ALL th in
    if is_conj(concl th) then flat (map equations (CONJUNCTS th))
    else if is_neg(concl th) then [EQF_INTRO th]
    else if is_eq(concl th) then [th]
    else [EQT_INTRO th] in
  let fixed = filter (fun t -> t != ht_set_step) ht_full_clauses in
  let rules =
    [RQ_BRACKETS;RQ_AFTER_KEYS] @ rq_eight @ ht_request_substitutions @ fixed @
    [ht_check_goals;ht_check_requests;ht_confirm;ht_read_spec;ht_spec_fold;ht_spec_end;
     ht_spec_step;ht_ask;ht_file_record;ht_before_record;ht_unpublish;
     ht_flt_policy;ht_flt_axioms;basis;ht_axiom_names;ht_axiom_key;ht_standard_meanings;
     ht_file_series;ht_file_add;ht_file_pass;ht_file_end;ht_exports;
     ht_cut_record;ht_cut_key;ht_cut_merge;ht_cut_insert;ht_cut_grants;
     ht_file_key;ht_after_keys;ht_find_key;ht_compare_names;ht_overlap;ht_shared;
     ht_generated;ht_counter;ht_counter_swaps;ht_make_swaps;ht_swaps;ht_entry_vars;
     ht_retype_entry;ht_retype_tm;ht_retype;ht_answers;RQ_DISCHARGE;
     ht_linst;ht_localize;ht_find_ref;ht_next_ref;ht_vinst;ht_inst_ref;
     ht_local_list;ht_lreplace;ht_lreplace_ref;ht_limage;
     HT_LANGUAGE_SCOPE;el 1 (CONJUNCTS ht_in_language);
     el 2 (CONJUNCTS ht_in_language);el 3 (CONJUNCTS ht_in_language);
     HT_TYPE_OK_EVAL;HT_NO_IND;el 0 (CONJUNCTS (SPEC_ALL ht_type_ok_RULES));
     el 1 (CONJUNCTS (SPEC_ALL ht_type_ok_RULES));
     ht_tyops;ht_schemes;ht_operators;ht_symbols;ht_arity;
     ht_tyvars;ht_tmvars;ht_symbol_instance;ht_instance_of;ht_bindings;
     ht_can_declare;ht_signature;ht_operator_fresh;ht_symbol_fresh;
     ht_parameters;ht_ordered_names;ht_earlier;ht_sealed;GSYM HT_SEALED_RHS;
     ht_user_var;ht_user;ht_const;ht_tyapp;ht_tyargs;HT_TAIL_EVAL;HT_STAMP_EVAL;
     LET_DEF;LET_END_DEF;HT_EL_EVAL;HT_MANY_EVAL;LENGTH;APPEND;LAST_CLAUSES;BUTLAST_CLAUSES;
     HD;TL;MEM;EX;ALL;FILTER;MAP;FST;SND;
     ht_lines;ht_push;ht_print;ht_bind;ht_read_lines;ht_text;ht_symbol;
     ht_read_index;ht_read_mag;ht_digit;ht_short;ht_scan;ht_value;ht_adjust;ht_skip;
     ht_read_pair;ht_read_tyline;ht_read_fun;ht_read_tmline;ht_read_node;ht_read_const;
     ht_typed_node;ht_candidate;ht_wt;ht_binder;typeof;domain;codomain;equation;
     ht_subpair;ht_read_pairs;ht_all_indices;ht_read_claim;ht_unlast;
     ht_one;ht_single_rule;ht_dual_rule;ht_abs_rule;ht_sub_rule;ht_read_inference;
     ht_read_name;ht_app;ht_var;ht_lambda;ht_red;ht_lookup;ht_eqoperand;ht_dest_eq;
     ht_replacement;ht_typevar;ACONV;RACONV;ALPHAVARS;TERM_UNION;VFREE_IN;
     REV_ASSOCD;TYPE_SUBST;o_THM] @ fst(chop_list 8 (CONJUNCTS ht_eval)) in
  flat (map equations rules);;
