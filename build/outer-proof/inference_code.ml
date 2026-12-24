(* The inference executable extends the cached driver by prefixing
   independently verified rule checks. *)
needs "../outer-proof/cached_code.ml";;
needs "../outer-proof/eqmp.ml";;

let HT_ADD_VALIDATOR = prove
 (`!head tail k. k < 256 /\ ht_cached_validator head k /\
    (!t. ~(word t:int64 = word k) ==> ht_skip_validator head t) /\
    (!t. t < 256 ==> ht_cached_validator tail t)
    ==> !t. t < 256 ==> ht_cached_validator (APPEND head tail) t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "skip") ASSUME_TAC))) THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `t:num = k` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CACHED_EXTEND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_CACHED_SKIP THEN ASM_SIMP_TAC[] THEN REMOVE_THEN "skip" MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`]]);;

let ht_inference_tail = new_definition
 `ht_inference_tail = APPEND ht_eqmp_mc (APPEND ht_deduct_mc ht_cached_tail_mc)`;;

let HT_INFERENCE_TAIL = prove
 (`!k. k < 256 ==> ht_cached_validator ht_inference_tail k`,
  REWRITE_TAC[ht_inference_tail] THEN
  MATCH_MP_TAC (SPECL [`ht_eqmp_mc`;`APPEND ht_deduct_mc ht_cached_tail_mc`;`80`] HT_ADD_VALIDATOR) THEN
  REWRITE_TAC[ARITH;HT_EQMP_VALIDATOR;HT_EQMP_SKIP] THEN
  MATCH_MP_TAC (SPECL [`ht_deduct_mc`;`ht_cached_tail_mc`;`90`] HT_ADD_VALIDATOR) THEN
  REWRITE_TAC[ARITH;HT_DEDUCT_VALIDATOR;HT_DEDUCT_SKIP;HT_CACHED_TAIL]);;

let ht_inference_validator_mc = new_definition
 `ht_inference_validator_mc = APPEND ht_precache_mc ht_inference_tail`;;

