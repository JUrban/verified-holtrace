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

(* Exact unsigned rounding expression used by dictionary_capacity. *)
let ht_pick_cap = new_definition
 `ht_pick_cap n b = n + val(word_and
      (word_sub (word(2 EXP b - 1)) (word n)) (word 16777215):int64)`;;

let HT_PICK_CAP = prove
 (`!n b. n <= 2 EXP 28 /\ b <= 24 ==>
    n <= ht_pick_cap n b /\ ht_pick_cap n b < 2 EXP 31 /\
    ht_pick_cap n b MOD 2 EXP 24 = 2 EXP b - 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_pick_cap] THENL
   [ARITH_TAC;
    MP_TAC(ISPECL [`word_sub (word(2 EXP b - 1)) (word n):int64`;`16777215`]
            (CONJUNCT1 VAL_WORD_AND_WORD_LE)) THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `2 EXP b <= 2 EXP 24` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LE_EXP;ARITH];ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `16777215 = 2 EXP 24 - 1`;VAL_WORD_AND_MASK_WORD;
                VAL_WORD_SUB;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n <= 2 EXP 28 ==> n < 2 EXP 64`;
       ARITH_RULE `m <= 2 EXP 24 ==> m - 1 < 2 EXP 64`;MOD_MOD_EXP_MIN;
       ARITH_RULE `MIN 64 24 = 24`] THEN
    CONV_TAC MOD_DOWN_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= 2 EXP 28 ==> n + (m + 2 EXP 64 - n) = m + 2 EXP 64`;
                 ARITH_RULE `2 EXP 64 = 2 EXP 40 * 2 EXP 24`;MOD_MULT_ADD;
                 MOD_LT;ARITH_RULE `m <= 2 EXP 24 ==> m - 1 < 2 EXP 24`]]);;

let HT_PICK_HASH = prove
 (`!n b k. n <= 2 EXP 28 /\ b <= 24 ==> ht_hash (ht_pick_cap n b) k < 2 EXP b`,
  MESON_TAC[HT_PICK_CAP;HT_HASH_RANGE]);;
