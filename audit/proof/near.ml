(* The near interner is used on packed keys in the two term pools.
   Keep the same bucket and chain layout as the compact interner. *)
needs "../../proof/compact.ml";;
needs "../../proof/dag.ml";;

let ht_near_mc = define_assert_from_elf "ht_near_mc" "../near.o"
 [0x48;0x89;0xc8;0x48;0xc1;0xe8;0x1e;0x44;0x8d;0x0c;0x09;0x44;
  0x39;0xc8;0x41;0x0f;0x42;0xc1;0xd1;0xe8;0x4c;0x69;0xc9;0x31;
  0xc0;0xc3;0x61;0x49;0xc1;0xe9;0x24;0x41;0x81;0xe1;0xff;0x03;
  0x00;0x00;0x44;0x01;0xc8;0x25;0xff;0xff;0xff;0x0f;0x21;0xd0;
  0x4d;0x8d;0x04;0xc0;0x45;0x8b;0x48;0x04;0x41;0x0f;0xab;0xc9;
  0x41;0x8b;0x00;0x73;0x12;0x48;0x3b;0x4c;0xc7;0xf0;0x74;0x25;
  0x8b;0x44;0xc7;0xf8;0x85;0xc0;0x75;0xf1;0x41;0x8b;0x00;0x39;
  0xd6;0x73;0x19;0x8d;0x14;0x36;0x48;0x89;0x0c;0xd7;0x48;0x89;
  0x44;0xd7;0x08;0x8d;0x42;0x02;0x45;0x89;0x48;0x04;0x41;0x89;
  0x00;0xd1;0xe8;0xc3;0x31;0xc0;0xc3];;

let HT_NEAR_EXEC = X86_MK_EXEC_RULE ht_near_mc;;

let ht_major = new_definition
 `ht_major (k:int64) =
     let a:int32 = word_zx (word_ushr k 30) in
     let b:int32 = word_zx (word_add k k) in
     word_ushr (if val a < val b then b else a) 1`;;

let ht_near = new_definition
 `ht_near cap (k:int64) =
     val(word_and (word_and
       (word_add (ht_major k)
         (word_and (word_zx (word_ushr (word_mul k (word 0x61c3c031)) 36)) (word 1023)))
       (word 268435455)) (word cap):int32)`;;

let HT_NEAR_BOUND = prove
 (`!cap k. ht_near cap k < 2 EXP 28`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_near] THEN
  MATCH_MP_TAC (ARITH_RULE `n <= 268435455 ==> n < 2 EXP 28`) THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `val(word_and
       (word_add (ht_major k)
         (word_and (word_zx (word_ushr (word_mul k (word 0x61c3c031)) 36)) (word 1023)))
       (word 268435455):int32)` THEN
  REWRITE_TAC[VAL_WORD_AND_LE;VAL_WORD_AND_WORD_LE]);;

let HT_NEAR_CMP = prove
 (`!x y:int32. ~(&(val x) - &(val y) = &(val(word_sub x y)):int) <=>
                val x < val y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES;DIMINDEX_32] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[INT_OF_NUM_SUB] THENL
   [ASM_ARITH_TAC; SUBGOAL_THEN `val(x:int32) < val(y:int32)` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(&(val(x:int32)):int) < &(val(y:int32))` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT];INT_ARITH_TAC]]);;

let HT_NEAR_DECODE = prove
 (`!k. ht_major k =
       word_ushr (if val(word_zx(word_ushr k 30):int32) < val(word_zx(word_add k k):int32)
                   then word_zx(word_add k k) else word_zx(word_ushr k 30)) 1`,
  REWRITE_TAC[ht_major;LET_DEF;LET_END_DEF]);;

let HT_MAJOR_VALUE = prove
 (`!k. val(ht_major k) =
     MAX (val(word_zx(word_ushr k 30):int32) DIV 2)
         (val(word_zx(word_add k k):int32) DIV 2)`,
  GEN_TAC THEN REWRITE_TAC[HT_NEAR_DECODE] THEN COND_CASES_TAC THEN
  REWRITE_TAC[VAL_WORD_USHR;EXP_1;MAX] THEN ASM_ARITH_TAC);;

let HT_MAJOR_ADD = prove
 (`!x y t:int64.
    let z = word_add (word_shl t 62)
               (word_add (word_shl (word_and x (word 2147483647)) 31)
                         (word_and y (word 2147483647))) in
    word_ushr (word_zx(word_ushr z 30):int32) 1 =
        word_zx(word_and x (word 2147483647)) /\
    word_ushr (word_zx(word_add z z):int32) 1 =
        word_zx(word_and y (word 2147483647))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN BITBLAST_TAC);;

let HT_MAJOR_PACK = prove
 (`!tag a b. tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31
     ==> val(ht_major (ht_pack tag a b)) = MAX a b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HT_MAJOR_VALUE;ht_pack] THEN
  MP_TAC(SPECL [`word a:int64`;`word b:int64`;`word tag:int64`] HT_MAJOR_ADD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;ARITH_RULE `2147483647 = 2 EXP 31 - 1`;
              WORD_AND_MASK_WORD;VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;WORD_SHL_WORD;GSYM WORD_ADD;WORD_ZX_WORD;
      ARITH_RULE `a < 2 EXP 31 ==> a < 2 EXP 64`;DIMINDEX_64;
      ARITH_RULE `2 EXP 62 * t + 2 EXP 31 * a + b = t * 2 EXP 62 + a * 2 EXP 31 + b`] THEN
  DISCH_THEN (fun th -> MP_TAC (CONJ (AP_TERM `val:int32->num` (CONJUNCT1 th))
                                      (AP_TERM `val:int32->num` (CONJUNCT2 th)))) THEN
  ASM_SIMP_TAC[VAL_WORD_USHR;EXP_1;VAL_WORD;DIMINDEX_32;MOD_LT;
       ARITH_RULE `a < 2 EXP 31 ==> a < 2 EXP 32`] THEN SIMP_TAC[]);;
