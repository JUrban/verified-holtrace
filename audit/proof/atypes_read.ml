(* The oldest operator is the built-in ind. Its private stamp is Bool,
   so the launcher need not supply a separate Bool ID. *)
needs "../outer-proof/bcontract.ml";;
needs "../../proof/opindex.ml";;
needs "../../proof/ascheme.ml";;

let ht_at_last = new_definition
 `ht_at_last ptr n = word_sub (word_add ptr (word(32*n)):int64) (word 8)`;;

let HT_AT_BOOL = prove
 (`!ds ptr rs prior s. ht_catalog rs prior ptr (ht_operators ds) s ==>
    ?i. prior i Bool /\
        read (memory :> bytes64 (ht_at_last ptr (LENGTH(ht_operators ds)))) s = word i`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_operators;ht_catalog;ht_op_row;ht_stamp;LENGTH;ht_at_last;
      WORD_RULE `word_sub (word_add p (word(32*SUC 0))) (word 8):int64 = word_add p (word 24)`] THEN
    MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC (SPEC `h:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_operators;ht_tyops;APPEND;ht_catalog;LENGTH] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`word_add ptr (word 32):int64`;`rs:(int64#num)list`;
     `prior:num->type->bool`;`s:x86state`]) THEN
  ASM_REWRITE_TAC[ht_at_last;ARITH_RULE `32*SUC n = 32 + 32*n`;WORD_ADD;WORD_ADD_ASSOC]);;

let HT_AT_SLOT = prove
 (`!layout prior old us vs s u ty.
    ht_space layout /\ ht_known prior old layout us vs s /\ ht_slot us u ty ==>
    u < 2 EXP 64 /\
    ?tb w. read (memory :> bytes64 (word_add (FST layout) (word 96))) s = tb /\
           read (memory :> bytes64 (word_add tb (word(8*u)))) s = w /\
           ht_known (ht_add_graph prior (val w) ty) old layout us vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_known;FST] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun def ->
    FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL def))) THEN STRIP_TAC)
    [ht_types_store;ht_dictionary;ht_type_fields] THEN
  SUBGOAL_THEN `ht_type_slot types ty
    (read (memory :> bytes64 (word_add tb (word(8*u)))) s)`
    (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC o REWRITE_RULE[ht_type_slot]) THENL
   [MATCH_MP_TAC HT_SLOT_READ THEN MAP_EVERY EXISTS_TAC [`us:type list`;`tys:int64 list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `val (word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(MATCH_MP HT_GRAPH_BOUND
      (CONJ (ASSUME `ht_graph (ht_tykey names) types ks`)
            (ASSUME `(types:num->type->bool) d ty`))) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_slot;ht_entries]) THEN
    REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`tb:int64`;`word d:int64`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[ht_add_graph] THEN ASM_MESON_TAC[]);;
