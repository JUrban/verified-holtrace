(* The only constructors visible to the instruction set are numbers
   and ordered pairs. The type-directed embeddings below are injective
   within each type. No HOL value is obtained by decoding an unchecked
   numeric pointer or treating different types as interchangeable. *)
needs "../../proof/rq_rules.ml";;
needs "../../proof/request_compute.ml";;

let rq_list = new_recursive_definition list_RECURSION
 `(rq_list (e:A->rq_data) [] = RQAtom 0) /\
  (rq_list e (CONS x xs) = RQPair (e x) (rq_list e xs))`;;

let rq_option = new_recursive_definition option_RECURSION
 `(rq_option (e:A->rq_data) NONE = RQAtom 0) /\
  (rq_option e (SOME x) = RQPair (e x) (RQAtom 0))`;;

let rq_prod = new_definition
 `rq_prod (e:A->rq_data) (f:B->rq_data) (x,y) = RQPair (e x) (f y)`;;

let rq_char = new_definition `rq_char c = RQAtom (ht_ascii c)`;;

let RQ_ATOM_EQ = prove
 (`!x y. RQAtom x = RQAtom y <=> x = y`, REWRITE_TAC[RQ_DATA_INJ]);;

let RQ_BOOL_EQ = prove
 (`!x y. rq_bool x = rq_bool y <=> (x <=> y)`,
  REWRITE_TAC[FORALL_BOOL_THM;rq_bool;RQ_DATA_INJ;ARITH]);;

let RQ_CHAR_EQ = prove
 (`!x y. rq_char x = rq_char y <=> x = y`,
  REWRITE_TAC[rq_char;RQ_DATA_INJ] THEN MESON_TAC[HT_CHAR]);;

let RQ_LIST_EQ = prove
 (`!e:A->rq_data. (!x y. e x = e y <=> x = y) ==>
                   !l m. rq_list e l = rq_list e m <=> l = m`,
  GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[rq_list;RQ_DATA_INJ;RQ_DATA_DISTINCT;CONS_11;NOT_CONS_NIL]);;

let RQ_OPTION_EQ = prove
 (`!e:A->rq_data. (!x y. e x = e y <=> x = y) ==>
                   !l m. rq_option e l = rq_option e m <=> l = m`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC (ISPEC t (cases "option")))
     [`l:A option`;`m:A option`] THEN
  ASM_REWRITE_TAC[rq_option;RQ_DATA_INJ;RQ_DATA_DISTINCT;option_INJ;option_DISTINCT]);;

let RQ_PROD_EQ = prove
 (`!e:A->rq_data f:B->rq_data.
   (!x y. e x = e y <=> x = y) ==> (!x y. f x = f y <=> x = y) ==>
   !l m. rq_prod e f l = rq_prod e f m <=> l = m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM;rq_prod;RQ_DATA_INJ;PAIR_EQ] THEN ASM_REWRITE_TAC[]);;

let RQ_CHAR_NUM = prove
 (`!n. rq_char (ht_char n) = RQAtom (n MOD 256)`,
  let small = prove
   (`!n. n < 256 ==> ht_ascii(ht_char n) = n`,
    CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[ht_char] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ht_ascii] THEN CONV_TAC NUM_REDUCE_CONV) in
  let mods = map (fun d -> CONV_RULE NUM_REDUCE_CONV
    (SPECL [`n:num`;mk_small_numeral d;mk_small_numeral (256/d)] MOD_MOD))
    [2;4;8;16;32;64;128;256] in
  GEN_TAC THEN REWRITE_TAC[rq_char;RQ_DATA_INJ] THEN
  SUBGOAL_THEN `ht_char n = ht_char (n MOD 256)` SUBST1_TAC THENL
   [REWRITE_TAC[ht_char;ODD_MOD;DIV_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN REWRITE_TAC mods;
    MATCH_MP_TAC small THEN REWRITE_TAC[MOD_LT_EQ;ARITH]]);;

let rq_type = new_recursive_definition type_RECURSION
 `(rq_type (Tyvar x) = RQPair (RQAtom 0) (rq_list rq_char x)) /\
  (rq_type Bool = RQAtom 1) /\ (rq_type Ind = RQAtom 2) /\
  (rq_type (Fun a b) = RQPair (RQAtom 3) (RQPair (rq_type a) (rq_type b)))`;;

let rq_term = new_recursive_definition term_RECURSION
 `(rq_term (Var n a) = RQPair (RQAtom 0) (RQPair (rq_list rq_char n) (rq_type a))) /\
  (rq_term (Equal a) = RQPair (RQAtom 1) (rq_type a)) /\
  (rq_term (Select a) = RQPair (RQAtom 2) (rq_type a)) /\
  (rq_term (Comb f x) = RQPair (RQAtom 3) (RQPair (rq_term f) (rq_term x))) /\
  (rq_term (Abs n a b) = RQPair (RQAtom 4)
      (RQPair (rq_list rq_char n) (RQPair (rq_type a) (rq_term b))))`;;

let rq_ref = new_recursive_definition ht_local_ref_RECURSION
 `(rq_ref (HBound k) = RQPair (RQAtom 0) (RQAtom k)) /\
  (rq_ref (HFree x) = RQPair (RQAtom 1) (rq_term x))`;;

let rq_local = new_recursive_definition ht_local_RECURSION
 `(rq_local (HLeaf r) = RQPair (RQAtom 0) (rq_ref r)) /\
  (rq_local (HEq a) = RQPair (RQAtom 1) (rq_type a)) /\
  (rq_local (HSel a) = RQPair (RQAtom 2) (rq_type a)) /\
  (rq_local (HApp f x) = RQPair (RQAtom 3) (RQPair (rq_local f) (rq_local x))) /\
  (rq_local (HLam a x) = RQPair (RQAtom 4) (RQPair (rq_type a) (rq_local x)))`;;

let rq_entry = new_recursive_definition ht_entry_RECURSION
 `(rq_entry (HDefine n t) = RQPair (RQAtom 0) (RQPair (rq_list rq_char n) (rq_term t))) /\
  (rq_entry (HSubset n k a r vs p) = RQPair (RQAtom 1)
    (RQPair (rq_list rq_char n) (RQPair (RQAtom k) (RQPair (rq_list rq_char a)
     (RQPair (rq_list rq_char r) (RQPair (rq_list (rq_list rq_char) vs) (rq_term p)))))))`;;

let rq_rule = new_recursive_definition ht_rule_RECURSION
 `(rq_rule (HRefl t) = RQPair (RQAtom 0) (rq_term t)) /\
  (rq_rule (HAssume t) = RQPair (RQAtom 1) (rq_term t)) /\
  (rq_rule (HBeta t) = RQPair (RQAtom 2) (rq_term t)) /\
  (rq_rule (HTrans i j) = RQPair (RQAtom 3) (RQPair (RQAtom i) (RQAtom j))) /\
  (rq_rule (HComb i j) = RQPair (RQAtom 4) (RQPair (RQAtom i) (RQAtom j))) /\
  (rq_rule (HAbs t i) = RQPair (RQAtom 5) (RQPair (rq_term t) (RQAtom i))) /\
  (rq_rule (HEqmp i j) = RQPair (RQAtom 6) (RQPair (RQAtom i) (RQAtom j))) /\
  (rq_rule (HDeduct i j) = RQPair (RQAtom 7) (RQPair (RQAtom i) (RQAtom j))) /\
  (rq_rule (HInst i sub) = RQPair (RQAtom 8)
    (RQPair (RQAtom i) (rq_list (rq_prod rq_term rq_term) sub))) /\
  (rq_rule (HType i tys) = RQPair (RQAtom 9)
    (RQPair (RQAtom i) (rq_list (rq_prod rq_type rq_type) tys)))`;;

let rq_request = new_recursive_definition ht_request_RECURSION
 `(rq_request HIdle = RQAtom 0) /\
  (rq_request (HOrdinary r) = RQPair (RQAtom 1) (rq_rule r)) /\
  (rq_request (HIntroduce d p) = RQPair (RQAtom 2) (RQPair (rq_entry d) (rq_term p))) /\
  (rq_request (HPostulate p) = RQPair (RQAtom 3) (rq_term p))`;;

let rq_inj_mp th a = CONV_RULE (DEPTH_CONV ETA_CONV) (MATCH_MP th a);;
let RQ_STRING_EQ = rq_inj_mp RQ_LIST_EQ RQ_CHAR_EQ;;

let rq_injective name ind enc rules =
  let ty = fst(dest_fun_ty(type_of enc)) in
  let x = mk_var("x",ty) and y = mk_var("y",ty) in
  let tm = list_mk_forall([x;y],mk_iff(mk_eq(mk_comb(enc,x),mk_comb(enc,y)),mk_eq(x,y))) in
  prove(tm,
    MATCH_MP_TAC ind THEN
    REPEAT (GEN_TAC ORELSE CONJ_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) THEN
    W (fun (_,g) -> STRUCT_CASES_TAC (SPEC (rand(rhs g)) (cases name))) THEN
    ASM_REWRITE_TAC (RQ_DATA_INJ::RQ_DATA_DISTINCT::injectivity name::
                     distinctness name::ARITH::rules));;

let RQ_TYPE_EQ = rq_injective "type" type_INDUCT `rq_type` [rq_type;RQ_STRING_EQ];;
let RQ_TERM_EQ = rq_injective "term" term_INDUCT `rq_term` [rq_term;RQ_STRING_EQ;RQ_TYPE_EQ];;
let RQ_REF_EQ = rq_injective "ht_local_ref" ht_local_ref_INDUCT `rq_ref` [rq_ref;RQ_TERM_EQ];;
let RQ_LOCAL_EQ = rq_injective "ht_local" ht_local_INDUCT `rq_local`
  [rq_local;RQ_TYPE_EQ;RQ_REF_EQ];;
let RQ_ENTRY_EQ = rq_injective "ht_entry" ht_entry_INDUCT `rq_entry`
  [rq_entry;RQ_STRING_EQ;rq_inj_mp RQ_LIST_EQ RQ_STRING_EQ;RQ_TERM_EQ];;
let RQ_RULE_EQ =
  let pairs th = rq_inj_mp RQ_LIST_EQ (rq_inj_mp (rq_inj_mp RQ_PROD_EQ th) th) in
  rq_injective "ht_rule" ht_rule_INDUCT `rq_rule`
    [rq_rule;RQ_TERM_EQ;pairs RQ_TERM_EQ;pairs RQ_TYPE_EQ];;
let RQ_REQUEST_EQ = rq_injective "ht_request" ht_request_INDUCT `rq_request`
  [rq_request;RQ_RULE_EQ;RQ_ENTRY_EQ;RQ_TERM_EQ];;
