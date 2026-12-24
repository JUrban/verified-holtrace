(* The combined routine uses the bucket selected by its caller. The two
   inlined objects are checked byte for byte against their own proofs. *)
needs "../../proof/insert.ml";;

let ht_intern_result = new_recursive_definition option_RECURSION
 `(ht_intern_result hash ks base tbl bins NONE s <=>
     read RAX s = word 0 /\ ht_storage hash ks base s /\ ht_heads hash ks tbl bins s) /\
  (ht_intern_result hash ks base tbl bins (SOME p) s <=>
     read RAX s = word(SND p) /\ ht_storage hash (FST p) base s /\
     ht_heads hash (FST p) tbl bins s)`;;


let ht_dictionary = new_definition
 `ht_dictionary hash cap base tbl bins ks s <=>
    ht_canonical ks /\ LENGTH ks <= cap /\
    ht_storage hash ks base s /\ ht_heads hash ks tbl bins s`;;

let HT_DICTIONARY_EMPTY = prove
 (`!hash cap base tbl bins s.
     ht_dictionary hash cap base tbl bins [] s <=>
     !i. i < bins ==> read (memory :> bytes64 (word_add tbl (word(8*i)))) s = word 0`,
  REWRITE_TAC[ht_dictionary;HT_CANONICAL;LENGTH;LE_0;ht_storage;ht_heads;
              ht_bucket;ht_records;FILTER;HT_FILTER_EMPTY;ht_head;ht_chain;ht_links;MEM]);;

let ht_intern_contract = new_definition
 `ht_intern_contract hash cap base tbl bins ks k s <=>
     if val(read RAX s) = 0 then
       ~MEM k ks /\ LENGTH ks = cap /\ ht_dictionary hash cap base tbl bins ks s
     else
       ?ks'. ht_dictionary hash cap base tbl bins ks' s /\
             val(read RAX s) = ht_id hash ks' k /\ MEM k ks' /\
             LENGTH ks' = (if MEM k ks then LENGTH ks else SUC(LENGTH ks)) /\
             (!i x. MEM (i,x) (ht_records ks) ==> MEM (i,x) (ht_records ks'))`;;

let HT_INTERN_LENGTH = prove
 (`!hash cap ks k ks' id. ht_intern hash cap ks k = SOME(ks',id) ==>
     LENGTH ks' = (if MEM k ks then LENGTH ks else SUC(LENGTH ks))`,
  REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;HT_ID_MISS] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN ASM_MESON_TAC[LENGTH]);;

let HT_INTERN_POST = prove
 (`!hash cap ks k base tbl bins s.
    ht_canonical ks /\ LENGTH ks <= cap /\ cap <= 2 EXP 60 /\
    ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s ==>
    ht_intern_contract hash cap base tbl bins ks k s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_intern_contract] THEN
  ASM_CASES_TAC `ht_intern hash cap ks k = NONE` THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_INTERN_FULL]) THEN
    ASM_REWRITE_TAC[ht_intern_result] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0;ht_dictionary] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?ks' id. ht_intern hash cap ks k = SOME(ks',id)`
    (X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `id:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_intern hash cap ks k = NONE)` THEN
    SPEC_TAC(`ht_intern hash cap ks k`,`p:(int64 list#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_intern_result] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`hash:int64->num`;`cap:num`;`ks:int64 list`;`k:int64`;
                `ks':int64 list`;`id:num`] HT_INTERN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `id < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP HT_RECORD_BOUND) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(word id:int64) = id` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN EXISTS_TAC `ks':int64 list` THEN
  ASM_REWRITE_TAC[ht_dictionary] THEN
  ASM_MESON_TAC[HT_ID_EXACT;HT_RECORD_KEY;HT_INTERN_LENGTH]);;
