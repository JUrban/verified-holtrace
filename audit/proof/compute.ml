(* Shared reduction rules for the two pure checking functions. *)
needs "../proof/calculate.ml";;

let HT_EL_EVAL = prove
 (`!n h t. EL n (CONS (h:A) t) = if n = 0 then h else EL (n-1) t`,
  INDUCT_TAC THEN REWRITE_TAC[NOT_SUC;HD;TL;EL;ARITH_RULE `SUC n - 1 = n`]);;

let HT_MANY_EVAL = prove
 (`!k f xs. ht_many (f:num list->(A#num list)option) k xs =
    if xs = [] then SOME []
    else if k = 0 then NONE
    else ht_bind (f xs)
           (\p. ht_bind (ht_many f (k-1) (SND p)) (\tail. SOME(CONS (FST p) tail)))`,
  INDUCT_TAC THEN REWRITE_TAC[ht_many;NOT_SUC;ARITH_RULE `SUC k - 1 = k`]);;

let ht_pure_compset () =
  let cs = Compute.basic_compset() in
  Compute.set_skip cs `COND:bool->A->A->A` (Some 1);
  num_compute_add_convs cs;
  let reverse_neq = map (CONV_RULE (RAND_CONV SYM_CONV) o SPEC_ALL) o CONJUNCTS in
  Compute.add_thms (reverse_neq term_DISTINCT @ reverse_neq type_DISTINCT) cs;
  Compute.add_thms
   [LET_DEF;LET_END_DEF;HT_EL_EVAL;HT_MANY_EVAL;LENGTH;APPEND;LAST_CLAUSES;BUTLAST_CLAUSES;
    HD;TL;MEM;EX;ALL;FILTER;MAP;FST;SND;PAIR_EQ;CONS_11;NOT_CONS_NIL;
    option_INJ;option_DISTINCT;MESON[option_DISTINCT] `~(NONE = SOME x)`;
    MESON[NOT_CONS_NIL] `~([] = CONS h t)`;term_INJ;term_DISTINCT;type_INJ;type_DISTINCT;
    ht_lines;ht_push;ht_print;ht_bind;ht_read_lines;ht_ascii;ht_text;ht_char;ht_symbol;
    ht_read_index;ht_read_mag;ht_digit;ht_short;ht_scan;ht_value;ht_adjust;ht_skip;
    ht_read_pair;ht_read_tyline;ht_read_fun;ht_read_tmline;ht_read_node;ht_read_const;
    ht_typed_node;ht_candidate;ht_wt;ht_binder;typeof;domain;codomain;equation;
    ht_subpair;ht_read_pairs;ht_all_indices;ht_read_claim;ht_unlast;
    ht_one;ht_single_rule;ht_dual_rule;ht_abs_rule;ht_sub_rule;ht_read_inference;
    ht_kind;ht_read_name;ht_reader;ht_resolve;ht_check;ht_replay;ht_eval;
    ht_app;ht_var;ht_lambda;ht_red;ht_lookup;ht_eqoperand;ht_dest_eq;
    ht_replacement;ht_typevar;ACONV;RACONV;ALPHAVARS;TERM_UNION;VFREE_IN;
    VSUBST;REV_ASSOCD;INST_DEF;INST_CORE;TYPE_SUBST;IS_RESULT;IS_CLASH;
    RESULT;CLASH;o_THM] cs;
  Compute.add_conv (`(=):char->char->bool`,2,CHAR_EQ_CONV) cs;
  cs;;

let ht_fixture path =
  let ic = open_in_bin path in
  let bytes = really_input_string ic (in_channel_length ic) in
  close_in ic; bytes;;

