(* The comparison uses a prefix representation of the exact named term.
   Tokens below 256 are nonterminal name bytes, 256..511 are terminal
   bytes. Empty names have a reserved code outside the machine alphabet. *)
needs "../../proof/names.ml";;

let ht_expected_name = new_recursive_definition list_RECURSION
 `(ht_expected_name "" = [521]) /\
  (ht_expected_name (CONS c cs) =
    if cs = "" then [256 + ht_ascii c]
    else CONS (ht_ascii c) (ht_expected_name cs))`;;

let ht_expected_type = new_recursive_definition type_RECURSION
 `(ht_expected_type Bool = [516]) /\
  (ht_expected_type Ind = [519]) /\
  (ht_expected_type (Tyvar x) = CONS 517 (ht_expected_name x)) /\
  (ht_expected_type (Fun a b) = CONS 518 (APPEND (ht_expected_type a) (ht_expected_type b)))`;;

let ht_expected_term = new_recursive_definition term_RECURSION
 `(ht_expected_term (Var x a) =
      CONS 512 (APPEND (ht_expected_name x) (ht_expected_type a))) /\
  (ht_expected_term (Equal a) = CONS 513 (ht_expected_type a)) /\
  (ht_expected_term (Select a) = CONS 520 (ht_expected_type a)) /\
  (ht_expected_term (Comb f v) = CONS 514 (APPEND (ht_expected_term f) (ht_expected_term v))) /\
  (ht_expected_term (Abs x a body) =
      CONS 515 (CONS 512 (APPEND (ht_expected_name x)
                        (APPEND (ht_expected_type a) (ht_expected_term body)))))`;;

let HT_EXPECT_BYTE = prove
 (`!c d. ht_ascii c = ht_ascii d <=> c = d`, MESON_TAC[HT_CHAR]);;

let ht_expect_name_spec =
 `!x y xs ys. APPEND (ht_expected_name x) xs = APPEND (ht_expected_name y) ys <=>
              x = y /\ xs = ys`;;

let HT_EXPECT_NAME = prove
 (ht_expect_name_spec,
  LIST_INDUCT_TAC THEN X_GEN_TAC `y:string` THEN
  STRUCT_CASES_TAC (ISPEC `y:string` list_CASES) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_expected_name;APPEND;CONS_11;NOT_CONS_NIL] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[APPEND;CONS_11;EQ_ADD_LCANCEL;HT_EXPECT_BYTE;CONJ_ASSOC] THEN
  MP_TAC(SPEC `h:char` HT_ASCII_BOUND) THEN MP_TAC(SPEC `h':char` HT_ASCII_BOUND) THEN ARITH_TAC);;


let HT_EXPECT_TYPE = prove
 (`!x y xs ys. APPEND (ht_expected_type x) xs = APPEND (ht_expected_type y) ys <=>
              x = y /\ xs = ys`,
  MATCH_MP_TAC type_INDUCT THEN REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC (SPEC `y:type` (cases "type")) THEN
  ASM_REWRITE_TAC[ht_expected_type;APPEND;GSYM APPEND_ASSOC;CONS_11;ARITH_EQ;
     type_INJ;type_DISTINCT;HT_EXPECT_NAME;CONJ_ASSOC]);;
let HT_EXPECT_TERM = prove
 (`!x y xs ys. APPEND (ht_expected_term x) xs = APPEND (ht_expected_term y) ys <=>
              x = y /\ xs = ys`,
  MATCH_MP_TAC term_INDUCT THEN REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC (SPEC `y:term` (cases "term")) THEN
  ASM_REWRITE_TAC[ht_expected_term;APPEND;GSYM APPEND_ASSOC;CONS_11;ARITH_EQ;
     term_INJ;term_DISTINCT;HT_EXPECT_NAME;HT_EXPECT_TYPE;CONJ_ASSOC]);;

let HT_EXPECT_INJ = prove
 (`!x y. ht_expected_term x = ht_expected_term y <=> x = y`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`x:term`;`y:term`;`[]:num list`;`[]:num list`]
     HT_EXPECT_TERM) THEN REWRITE_TAC[APPEND_NIL]);;
