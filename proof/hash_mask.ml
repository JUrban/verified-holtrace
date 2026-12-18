(* The interner only needs its general bound. Characterize which pages
   it can touch when the caller uses a contiguous low-bit mask. *)
needs "../../proof/bind.ml";;

let HT_HASH_MASK = prove
 (`!cap k b. cap MOD (2 EXP 24) = 2 EXP b - 1
     ==> ht_hash cap k = val(word_mul k (word 0x61c88647):int64) DIV (2 EXP 32) MOD (2 EXP b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ht_hash;ARITH_RULE `16777215 = 2 EXP 24 - 1`] THEN
  ONCE_REWRITE_TAC[prove (
    `word_and (word_and x m) c:int64 = word_and x (word_and c m)`,CONV_TAC WORD_BLAST)] THEN
  REWRITE_TAC[CONJUNCT1 WORD_AND_MASK_WORD;VAL_WORD;DIMINDEX_64;
              MOD_MOD_EXP_MIN;ARITH_RULE `MIN 64 24 = 24`] THEN
  ASM_REWRITE_TAC[VAL_WORD_AND_MASK_WORD;VAL_WORD_USHR]);;

let HT_HASH_RANGE = prove
 (`!cap k b. cap MOD (2 EXP 24) = 2 EXP b - 1 ==> ht_hash cap k < 2 EXP b`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HT_HASH_MASK;MOD_LT_EQ;EXP_EQ_0;ARITH]);;

