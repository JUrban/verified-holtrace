(* In both halves, the last occupied word represents the head of the list. *)
needs "../../proof/seal_code.ml";;

let ht_seal_ref = new_recursive_definition ht_seal_job_RECURSION
 `(ht_seal_ref (types:num->type->bool) (nodes:num->term->bool) (k:int64) (i:int64) (HInspect tm) <=>
     k = word 0 /\ nodes (val i) tm) /\
  (ht_seal_ref types nodes k i (HCover ty) <=> k = word 1 /\ types (val i) ty) /\
  (ht_seal_ref types nodes k i (HGather ty) <=> k = word 2 /\ types (val i) ty) /\
  (ht_seal_ref types nodes k i (HScope v) <=> k = word 3 /\ nodes (val i) v)`;;

let ht_seal_store = new_recursive_definition list_RECURSION
 `(ht_seal_store types nodes m p [] <=> T) /\
  (ht_seal_store types nodes m p (CONS j js) <=>
     ht_seal_store types nodes m p js /\
     let w = read (bytes64 (ht_cell p (LENGTH js))) m in
     ht_seal_ref types nodes (word_ushr w 32) (ht_seal_id w) j)`;;

let HT_SEAL_UNIQUE = prove
 (`!types nodes k i j l. ht_codes types /\ ht_codes nodes /\
    ht_seal_ref types nodes k i j /\ ht_seal_ref types nodes k i l ==> j = l`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `j:ht_seal_job` (cases "ht_seal_job")) THEN
  STRUCT_CASES_TAC (ISPEC `l:ht_seal_job` (cases "ht_seal_job")) THEN
  REWRITE_TAC[ht_seal_ref;ht_codes;ht_seal_job_INJ;ht_seal_job_DISTINCT;GSYM VAL_EQ;
              VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN (ASM_ARITH_TAC ORELSE ASM_MESON_TAC[]));;

let HT_SEAL_STORE = REWRITE_RULE[LET_DEF;LET_END_DEF] ht_seal_store;;

let HT_SEAL_KEEP = prove
 (`!js types nodes p s t.
    ht_seal_store types nodes (read memory s) p js /\ ht_poly_unchanged p (LENGTH js) s t
    ==> ht_seal_store types nodes (read memory t) p js`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[HT_SEAL_STORE;ht_poly_unchanged;LENGTH;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ht_poly_unchanged;READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let HT_SEAL_PUSH = prove
 (`!types nodes p s t js j k i.
    ht_seal_store types nodes (read memory s) p js /\
    ht_poly_unchanged p (LENGTH js) s t /\
    read (memory :> bytes64 (ht_cell p (LENGTH js))) t = ht_seal_word k i /\
    val k < 2 EXP 32 /\ val i < 2 EXP 32 /\ ht_seal_ref types nodes k i j
    ==> ht_seal_store types nodes (read memory t) p (CONS j js)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_SEAL_STORE;READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HT_SEAL_UNPACK] THEN MATCH_MP_TAC HT_SEAL_KEEP THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;
