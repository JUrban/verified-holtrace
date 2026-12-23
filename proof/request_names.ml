(* A separate permutation of generated type names per declaration.
   A swap list cannot merge or split variables. *)
needs "../proof/plain_theory.ml";;
needs "../proof/fermat_slice.ml";;

let ht_swaps = new_recursive_definition list_RECURSION
 `(ht_swaps [] (x:A) = x) /\
  (ht_swaps (CONS h t) x =
    ht_swaps t (if x = FST h then SND h else if x = SND h then FST h else x))`;;

let HT_SWAPS_INJ = prove
 (`!l x y:A. ht_swaps l x = ht_swaps l y <=> x = y`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_swaps] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[]);;

let ht_counter = new_definition
 `ht_counter s <=> ~(s = "") /\ HD s = HD "?" /\ ~(TL s = "") /\
   ALL (\c. 48 <= ht_ascii c /\ ht_ascii c <= 57) (TL s)`;;

let ht_generated = new_definition
 `ht_generated vs <=> ALL (\h. ht_counter (FST h) /\ ht_counter (SND h)) vs`;;

let HT_SWAPS_FIXED = prove
 (`!vs x. ht_generated vs /\ ~ht_counter x ==> ht_swaps vs x = x`,
  REWRITE_TAC[ht_generated] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ALL;ht_swaps] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]);;

(* Independent of the files. If present, the nine definitions behind
   eta, choice and infinity must have their HOL Light meanings. *)
let ht_axiom_names = new_definition
 `ht_axiom_names = ["T";"!";"/\\";"==>";"?";"F";"~";"ONE_ONE";"ONTO"]`;;

let ht_axiom_basis = new_definition
 `ht_axiom_basis =
    FILTER (\d. EX (\s. MEM (FST s) ht_axiom_names) (ht_schemes d)) ht_flt_plan`;;

let HT_AXIOM_BASIS =
  let compute = ht_language_compute
    [ht_axiom_names;ht_axiom_basis;ht_flt_plan;ht_flt_axioms] in
  EQT_ELIM(compute `LENGTH ht_axiom_basis = 9 /\ ht_signature ht_axiom_basis /\
                    ALL (ht_in_language ht_axiom_basis) ht_flt_axioms`);;

(* The HOLTrace exporter sometimes replaces the lambda variable f in
   ONE_ONE and ONTO with a temporary such as _2064. Keep the constant
   name, types and all free names fixed. Subsets have no such key. *)
let ht_axiom_key = new_recursive_definition ht_entry_RECURSION
 `(ht_axiom_key (HDefine n t) = SOME(n,ht_localize t [])) /\
  (ht_axiom_key (HSubset name k a r vs p) = NONE)`;;

let ht_standard_meanings = new_definition
 `ht_standard_meanings ds <=>
    ALL (\d. if EX (\s. MEM (FST s) ht_axiom_names) (ht_schemes d)
             then ~(ht_axiom_key d = NONE) /\
                  EX (\e. ht_axiom_key d = ht_axiom_key e) ht_axiom_basis
             else T) ds`;;

let HT_AXIOM_KEY = prove
 (`!d e n ty. MEM (n,ty) (ht_schemes d) /\ ~(ht_axiom_key d = NONE) /\
              ht_axiom_key d = ht_axiom_key e
              ==> ?t u. d = HDefine n t /\ e = HDefine n u /\ ACONV t u`,
  MATCH_MP_TAC ht_entry_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `e:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_axiom_key;option_DISTINCT;option_INJ;ht_schemes;MEM;PAIR_EQ;
              HT_LOCAL_ACONV] THEN MESON_TAC[]);;

let HT_STANDARD_MEANINGS = prove
 (`!ds d n ty. ht_standard_meanings ds /\ MEM d ds /\
     MEM (n,ty) (ht_schemes d) /\ MEM n ht_axiom_names ==>
     ?t u. d = HDefine n t /\ MEM (HDefine n u) ht_axiom_basis /\ ACONV t u`,
  REWRITE_TAC[ht_standard_meanings;GSYM ALL_MEM;GSYM EX_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `d:ht_entry`) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `e:ht_entry` STRIP_ASSUME_TAC)) THEN
    MP_TAC (SPECL [`d:ht_entry`;`e:ht_entry`;`n:string`;`ty:type`] HT_AXIOM_KEY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:term` (X_CHOOSE_THEN `u:term` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`t:term`;`u:term`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `MEM (e:ht_entry) ht_axiom_basis` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[FST]]);;

(* Pair variables in traversal order. The order only proposes a permutation.
   Compare the whole entry or the whole sequent after applying it. *)
let ht_make_swaps = new_recursive_definition list_RECURSION
 `(ht_make_swaps [] (ys:string list) = []:(string#string)list) /\
  (ht_make_swaps (CONS x xs) ys =
     if ys = [] then [] else
     let r = ht_make_swaps xs (TL ys) in CONS (x,ht_swaps r (HD ys)) r)`;;

let ht_entry_vars = new_recursive_definition ht_entry_RECURSION
 `(ht_entry_vars (HDefine n t) = ht_tmvars t) /\
  (ht_entry_vars (HSubset n k a r vs p) = APPEND vs (ht_tmvars p))`;;

let ht_counter_swaps = new_definition
 `ht_counter_swaps d e =
    ht_make_swaps (FILTER ht_counter (ht_entry_vars d)) (FILTER ht_counter (ht_entry_vars e))`;;

let ht_retype = new_recursive_definition type_RECURSION
 `(ht_retype g (Tyvar x) = Tyvar (g x)) /\
  (ht_retype g Bool = Bool) /\ (ht_retype g Ind = Ind) /\
  (ht_retype g (Fun a b) = Fun (ht_retype g a) (ht_retype g b))`;;

let ht_retype_tm = new_recursive_definition term_RECURSION
 `(ht_retype_tm g (Var n a) = Var n (ht_retype g a)) /\
  (ht_retype_tm g (Equal a) = Equal (ht_retype g a)) /\
  (ht_retype_tm g (Select a) = Select (ht_retype g a)) /\
  (ht_retype_tm g (Comb s t) = Comb (ht_retype_tm g s) (ht_retype_tm g t)) /\
  (ht_retype_tm g (Abs n a t) = Abs n (ht_retype g a) (ht_retype_tm g t))`;;

let ht_retype_entry = new_recursive_definition ht_entry_RECURSION
 `(ht_retype_entry g (HDefine n t) = HDefine n (ht_retype_tm g t)) /\
  (ht_retype_entry g (HSubset n k a r vs p) =
     HSubset n k a r (MAP g vs) (ht_retype_tm g p))`;;

let ht_overlap = new_definition
 `ht_overlap d e <=>
    EX (\x. MEM (FST x) (MAP FST (ht_schemes e))) (ht_schemes d) \/
    EX (\x. MEM (FST x) (MAP FST (ht_tyops e))) (ht_tyops d)`;;

let ht_shared = new_definition
 `ht_shared src ds = FILTER (\d. EX (ht_overlap d) ds) src`;;

let ht_compare_names = new_definition
 `ht_compare_names src ds <=>
    ht_signature (ht_shared src ds) /\
    ALL (\d. ALL (\e. if ht_overlap d e then
       let vs = ht_counter_swaps d e in
       ht_generated vs /\ ht_retype_entry (ht_swaps vs) d = e
       else T) ds) src`;;

let ht_definitions_agree = new_definition
 `ht_definitions_agree src ds <=>
    ht_signature (ht_shared src ds) /\ ht_retains src (ht_shared src ds) /\
    (!d e. MEM d src /\ MEM e ds /\ ht_overlap d e ==>
       ?g. (!x y. g x = g y ==> x = y) /\ (!x. ~ht_counter x ==> g x = x) /\
           ht_retype_entry g d = e)`;;

let HT_COMPARE_NAMES = prove
 (`!src ds. ht_compare_names src ds ==> ht_definitions_agree src ds`,
  REWRITE_TAC[ht_compare_names;ht_definitions_agree;GSYM ALL_MEM;LET_DEF;LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_retains;ht_shared;MEM_FILTER] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `d:ht_entry`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `e:ht_entry`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `ht_swaps (ht_counter_swaps d e)` THEN
    ASM_REWRITE_TAC[HT_SWAPS_INJ] THEN ASM_MESON_TAC[HT_SWAPS_FIXED]]);;
