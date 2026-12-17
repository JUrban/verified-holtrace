(* Proof-producing evaluation of concrete fixtures, independent of the
   specialized x86 automaton. No assumptions about the expected result. *)
needs "../proof/named.ml";;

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

let ht_compute =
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
    RESULT;CLASH;o_THM;ht_scoped;ht_tyvars;ht_tmvars;ht_rhs;ht_fresh;ht_context;
    ht_define;ht_origin;ht_bindings;ht_instance;ht_decl;ht_unfold;ht_try;
    ht_ctxterm;ht_ctxreader;ht_expand;ht_user;ht_const;ht_flatten_ctx;ht_denote;
    ht_erase;ht_definition;ht_named_context;ht_named_decl;ht_surface;ht_named_term;
    ht_user_var;ht_permitted;ht_defclaim;ht_named_reader;ht_erase_list;ht_named] cs;
  Compute.add_conv (`(=):char->char->bool`,2,CHAR_EQ_CONV) cs;
  Compute.WEAK_CBV_CONV cs;;

let ht_fixture path =
  let ic = open_in_bin path in
  let bytes = really_input_string ic (in_channel_length ic) in
  close_in ic; bytes;;

let ht_run_function fn bytes =
  let xs = mk_list(List.init (String.length bytes) (fun i ->
    mk_small_numeral (Char.code bytes.[i])),`:num`) in
  ht_compute (mk_comb(fn,xs));;

let ht_evaluate = ht_run_function `ht_check`;;
let ht_expanded = ht_run_function `ht_expand`;;

let ht_checked_beta bytes =
  let th = ht_evaluate bytes in
  let goal = `SOME([]:term list,
     Comb (Comb (Equal Bool) (Comb (Abs "p" Bool (Var "p" Bool)) (Var "p" Bool)))
          (Var "p" Bool))` in
  if hyp th <> [] || not(aconv (rand(concl th)) goal)
  then failwith "wrong beta proof" else th;;

let HT_REFL_FILE = ht_checked_beta(ht_fixture "../tests/refl.50");;
let HT_DERIVE_FILE = ht_checked_beta(ht_fixture "../tests/derive.50");;
let ht_pure_bytes = ht_fixture "../tests/pure.50";;
let HT_PURE_FILE = ht_checked_beta ht_pure_bytes;;
let HT_PURE_CONCLUSION = MATCH_MP HT_CHECK_SOUND HT_PURE_FILE;;

let ht_reject_change (before,after) =
  let lines = String.split_on_char '\n' ht_pure_bytes in
  if length(filter ((=) before) lines) <> 1 then failwith "mutation is not unique";
  let bs = String.concat "\n" (map (fun s -> if s = before then after else s) lines) in
  let th = ht_evaluate bs in
  if hyp th <> [] || rand(concl th) <> `NONE:(term list#term)option`
  then failwith ("expected rejection of " ^ after) else th;;

let ht_rejections = map ht_reject_change
  ["HOLTrace 1","HOLTrace 2"; "aA","a"; "R!","X!"; "R!","C!x";
   "T!$#","T!#$"; "T!$#","T!$"; "S!$!","S!!"; "S!$!","S!#!";
   "F#!","F!!"; "E!@","E@!"; "B#","B!"; "V@!","V@@"; "P^!","P!!";
   "U8","U80"; "Z!@","Z!!\nZ!!"; "V$!","V$!\nt!";
   "/!HT_PURE_BETA","/!HT_PURE_BETA\n/!HT_PURE_BETA"];;

let ht_truth_bytes = ht_fixture "../tests/truth.50";;

let ht_check_expansion bytes result =
  let th = ht_expanded bytes in
  if hyp th <> [] || not(aconv (rand(concl th)) result)
  then failwith "incorrect expansion result" else th;;

let HT_TRUTH_FILE = ht_check_expansion ht_truth_bytes
 `SOME([("T",Comb (Comb (Equal (Fun Bool Bool)) (Abs "p" Bool (Var "p" Bool)))
                  (Abs "p" Bool (Var "p" Bool)))],
        []:term list,
        Comb (Comb (Equal (Fun Bool Bool)) (Abs "p" Bool (Var "p" Bool)))
             (Abs "p" Bool (Var "p" Bool)))`;;

let HT_OMITTED_FILE =
  let rhs = `Comb (Comb (Equal (Fun Bool Bool)) (Abs "p" Bool (Var "p" Bool)))
                  (Abs "p" Bool (Var "p" Bool))` in
  let result = vsubst [rhs,`r:term`] `SOME([("T",r)],[]:term list,r === r)` in
  ht_check_expansion (ht_fixture "../tests/omitted.50")
                     (rand(concl(ht_compute result)));;

let ht_decl_rejections = map
 (fun (before,after) ->
   let lines = String.split_on_char '\n' ht_truth_bytes in
   if length(filter ((=) before) lines) <> 1 then failwith "ambiguous declaration mutation";
   let bytes = String.concat "\n" (map (fun s -> if s = before then after else s) lines) in
   ht_check_expansion bytes `NONE:((string#term)list#term list#term)option`)
 ["C!T","C!F"; "C!T","C!"; "C!T","C!T\nC!T"; "C!T","C@T";
  "e%^!","e%^$"; "c%T","c%F"; "c%T","c!T"; "C!T","c%T\nC!T";
  "C!T","X!"; "R&","C$T"];;

let HT_CHECK_DEFINITION_CASES =
  let th = ht_compute
   `(~ht_rhs Bool ((Abs "x" (Tyvar "A") (Var "x" (Tyvar "A"))) ===
                      (Abs "x" (Tyvar "A") (Var "x" (Tyvar "A"))))) /\
     ~ht_fresh [] "=" /\ ~ht_fresh [] "@" /\
     ht_instance (Abs "x" (Tyvar "A") (Var "x" (Tyvar "A"))) (Fun Bool Bool) =
       SOME (Abs "x" Bool (Var "x" Bool)) /\
     ht_instance (Abs "x" (Tyvar "A") (Var "x" (Tyvar "A"))) (Fun Bool Ind) =
       NONE` in
  EQT_ELIM th;;

let ht_check_named bytes result =
  let th = ht_run_function `ht_named` bytes in
  if hyp th <> [] || not(aconv (rand(concl th)) result)
  then failwith "incorrect named result" else th;;

let ht_truth_result =
  `SOME([("T",
       Comb (Comb (Equal (Fun Bool Bool)) (Abs "vp" Bool (Var "vp" Bool)))
            (Abs "vp" Bool (Var "vp" Bool)),
       Comb (Comb (Equal (Fun Bool Bool)) (Abs "p" Bool (Var "p" Bool)))
            (Abs "p" Bool (Var "p" Bool)))],
       []:term list,Var "cT" Bool)`;;

let HT_NAMED_TRUTH = ht_check_named ht_truth_bytes ht_truth_result;;

let HT_NAMED_OMITTED =
  let eq = `Comb (Comb (Equal Bool) (Var "cT" Bool)) (Var "cT" Bool)` in
  let expected = subst [eq,`Var "cT" Bool`] ht_truth_result in
  ht_check_named (ht_fixture "../tests/omitted.50") expected;;

let HT_NAMED_PURE = ht_check_named ht_pure_bytes
 `SOME([]:(string#term#term)list,[]:term list,
     Comb (Comb (Equal Bool) (Comb (Abs "vp" Bool (Var "vp" Bool)) (Var "vp" Bool)))
          (Var "vp" Bool))`;;

(* The final assertion now spells out the expansion instead of the
   constant. An expansion-only comparison cannot catch this substitution. *)
let ht_alias_bytes =
  let lines = String.split_on_char '\n' ht_truth_bytes in
  if length(filter ((=) "t9") lines) <> 1 then failwith "ambiguous claim";
  String.concat "\n" (map (fun s -> if s = "t9" then "t7" else s) lines);;

let HT_ALIAS_EXPANSION = ht_check_expansion ht_alias_bytes (rand(concl HT_TRUTH_FILE));;
let HT_ALIAS_REJECT = ht_check_named ht_alias_bytes
 `NONE:((string#term#term)list#term list#term)option`;;
