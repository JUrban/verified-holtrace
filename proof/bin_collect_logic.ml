(* The work list is newest first. Inputs come in increasing memory
   order. Set semantics permits reusing a handle whose enumeration
   order differs from the work list. Later premise words can still
   depend on which order the implementation chose. *)
needs "../../proof/bin_collect_code.ml";;

let ht_hc_add = new_definition
 `ht_hc_add (x:int32) ys = if MEM x ys then ys else CONS x ys`;;

let ht_hc_union = new_recursive_definition list_RECURSION
 `(ht_hc_union ys [] = ys) /\
  (ht_hc_union ys (CONS x xs) = ht_hc_union (ht_hc_add x ys) xs)`;;

let ht_hc_distinct = new_definition
 `ht_hc_distinct (xs:int32 list) <=> CARD(set_of_list xs) = LENGTH xs`;;

let HT_HC_ADD = prove
 (`!x ys. set_of_list (ht_hc_add x ys) = x INSERT set_of_list ys /\
    (ht_hc_distinct ys ==> ht_hc_distinct (ht_hc_add x ys))`,
  REWRITE_TAC[ht_hc_add;ht_hc_distinct;GSYM IN_SET_OF_LIST] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[set_of_list;LENGTH;
    CARD_CLAUSES;FINITE_SET_OF_LIST] THEN ASM SET_TAC[]);;

let HT_HC_UNION = prove
 (`!xs ys. set_of_list (ht_hc_union ys xs) = set_of_list ys UNION set_of_list xs /\
    (ht_hc_distinct ys ==> ht_hc_distinct (ht_hc_union ys xs))`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ht_hc_union;HT_HC_ADD;set_of_list;UNION_EMPTY] THEN
  SET_TAC[]);;

let HT_HC_MONO = prove
 (`!ys xs. ht_hc_distinct ys ==> LENGTH ys <= LENGTH(ht_hc_union ys xs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`xs:int32 list`;`ys:int32 list`] HT_HC_UNION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_hc_distinct]) THEN
  ASM_MESON_TAC[CARD_SUBSET;FINITE_SET_OF_LIST;SET_RULE `a = b UNION c ==> b SUBSET a`]);;

let HT_HC_SAME = prove
 (`!xs ys. ht_hc_distinct xs /\ set_of_list xs SUBSET set_of_list ys /\ LENGTH xs = LENGTH ys
    ==> set_of_list xs = set_of_list ys`,
  REWRITE_TAC[ht_hc_distinct] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[FINITE_SET_OF_LIST] THEN
  MP_TAC(ISPEC `ys:int32 list` CARD_SET_OF_LIST_LE) THEN
  SUBGOAL_THEN `CARD(set_of_list (xs:int32 list)) <= CARD(set_of_list (ys:int32 list))` MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[FINITE_SET_OF_LIST];ASM_ARITH_TAC]);;

let HT_HC_REUSE = prove
 (`!ys xs.
    (ht_hc_distinct ys /\ LENGTH(ht_hc_union ys xs) = LENGTH ys ==>
       set_of_list (ht_hc_union ys xs) = set_of_list ys) /\
    (ht_hc_distinct xs /\ LENGTH(ht_hc_union ys xs) = LENGTH xs ==>
       set_of_list (ht_hc_union ys xs) = set_of_list xs)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC HT_HC_SAME THEN ASM_REWRITE_TAC[HT_HC_UNION] THEN SET_TAC[]);;

let HT_HC_FORMS = prove
 (`!g ys xs. ht_bh_forms g (ht_hc_union ys xs) = ht_bh_forms g ys UNION ht_bh_forms g xs`,
  REWRITE_TAC[ht_bh_forms;HT_HC_UNION;IMAGE_UNION]);;
