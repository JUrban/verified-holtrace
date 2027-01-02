(* The fast walk and the slow retry share one assignment. Keys are the
   unique graph IDs of typed user variables. A zero value means that the
   variable has not been visited in this step. The two lists run newest
   first, as in the append-only memory invariant. *)
needs "../../proof/bin_filter.ml";;

let ht_match_book_INDUCT,ht_match_book_RECURSION = define_type
 "ht_match_book = HTBook (int32->int32) (int32 list) (int32 list) int64 int64";;

let ht_mb_map = new_recursive_definition ht_match_book_RECURSION
 `ht_mb_map (HTBook m bd pb bt av) = m`;;
let ht_mb_bound = new_recursive_definition ht_match_book_RECURSION
 `ht_mb_bound (HTBook m bd pb bt av) = bd`;;
let ht_mb_passed = new_recursive_definition ht_match_book_RECURSION
 `ht_mb_passed (HTBook m bd pb bt av) = pb`;;
let ht_mb_values = new_recursive_definition ht_match_book_RECURSION
 `ht_mb_values (HTBook m bd pb bt av) = bt`;;
let ht_mb_binders = new_recursive_definition ht_match_book_RECURSION
 `ht_mb_binders (HTBook m bd pb bt av) = av`;;

let ht_mb_set = new_definition
 `ht_mb_set b i j f =
     HTBook (\k. if k = i then j else ht_mb_map b k)
       (CONS i (ht_mb_bound b)) (ht_mb_passed b)
       (word_or (ht_mb_values b) f) (ht_mb_binders b)`;;

let ht_mb_pass = new_definition
 `ht_mb_pass b i f =
     HTBook (ht_mb_map b) (ht_mb_bound b) (CONS i (ht_mb_passed b))
       (ht_mb_values b) (word_or (ht_mb_binders b) f)`;;

let ht_mb_empty = new_definition
 `ht_mb_empty = HTBook (\k. word 0) [] [] (word 0) (word 0)`;;

let ht_mb_active = new_definition
 `ht_mb_active (bits:string->ht_plain_type->num) (mask:int64) x a <=>
     ?n. x = ht_user n /\ bit (bits n a) mask`;;

let ht_mb_valid = new_definition
 `ht_mb_valid es bits mask live g b <=>
   (!i. ~(ht_mb_map b i = word 0) <=> MEM i (ht_mb_bound b)) /\
   (!i. MEM i (ht_mb_bound b) ==>
      live i /\ live (ht_mb_map b i) /\
      ht_bin_filter bits (g (ht_mb_map b i)) (ht_mb_values b) /\
      ?x a. g i = HVarM (ht_user x) a /\ bit (bits x a) (mask:int64) /\
            ht_pgood es (g (ht_mb_map b i)) a) /\
   (!i. MEM i (ht_mb_passed b) ==>
      live i /\ ?x a. g i = HVarM (ht_user x) a /\ bit (bits x a) (ht_mb_binders b))`;;

let ht_mb_extends = new_definition
 `ht_mb_extends b c <=>
    (!i. ~(ht_mb_map b i = word 0) ==> ht_mb_map c i = ht_mb_map b i) /\
    (!i. MEM i (ht_mb_passed b) ==> MEM i (ht_mb_passed c)) /\
    (!k. bit k (ht_mb_values b) ==> bit k (ht_mb_values c))`;;

let HT_MB_EXTENDS = prove
 (`(!b. ht_mb_extends b b) /\
   (!b c d. ht_mb_extends b c /\ ht_mb_extends c d ==> ht_mb_extends b d) /\
   (!b i f. ht_mb_extends b (ht_mb_pass b i f)) /\
   (!b i j f. ht_mb_map b i = word 0 ==> ht_mb_extends b (ht_mb_set b i j f))`,
  REWRITE_TAC[ht_mb_extends;ht_mb_set;ht_mb_pass;ht_mb_map;ht_mb_passed;ht_mb_values;
              BIT_WORD_OR_ALT;MEM] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_MB_VALID_EMPTY = prove
 (`!es bits mask live g. ht_mb_valid es bits mask live g ht_mb_empty`,
  REWRITE_TAC[ht_mb_valid;ht_mb_empty;ht_mb_map;ht_mb_bound;ht_mb_passed;MEM]);;

let HT_MB_VALID_PASS = prove
 (`!es bits mask live g b i f x a.
     ht_mb_valid es bits mask live g b /\ live i /\ g i = HVarM (ht_user x) a /\
     ht_bin_filter bits (g i) f
     ==> ht_mb_valid es bits mask live g (ht_mb_pass b i f)`,
  REWRITE_TAC[ht_mb_valid;ht_mb_pass;ht_mb_map;ht_mb_bound;ht_mb_passed;ht_mb_values;
              ht_mb_binders;MEM;BIT_WORD_OR_ALT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[HT_BIN_VARIABLE_BIT]);;

let HT_MB_VALID_SET = prove
 (`!es bits mask live g b i j f x a.
    ht_mb_valid es bits mask live g b /\ live i /\ live j /\ ~(j = word 0) /\
    g i = HVarM (ht_user x) a /\ bit (bits x a) mask /\
    ht_pgood es (g j) a /\ ht_bin_filter bits (g j) f
    ==> ht_mb_valid es bits mask live g (ht_mb_set b i j f)`,
  REWRITE_TAC[ht_mb_valid;ht_mb_set;ht_mb_map;ht_mb_bound;ht_mb_passed;
              ht_mb_values;ht_mb_binders;MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `k:int32` THEN ASM_CASES_TAC `(k:int32) = i` THEN
  ASM_REWRITE_TAC[ht_bin_filter;BIT_WORD_OR_ALT] THEN ASM_MESON_TAC[ht_bin_filter]);;
