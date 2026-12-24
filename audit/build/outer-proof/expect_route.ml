(* Dispatch at byte 69 emits the next expected token and zero, one or
   two child references. These blocks never touch memory or the stack. *)
needs "../../proof/expect.ml";;
needs "../outer-proof/goal_terms.ml";;
needs "../outer-proof/visit_run.ml";;
needs "../../proof/expect_tokens.ml";;

let ht_ex_emit = new_definition
 `ht_ex_emit pc n (children:(num#int64)list) s <=>
    read RCX s = word n /\
    (if children = [] then read RIP s = word(pc+267)
     else read RDX s = word(FST(HD children)) /\ read RAX s = SND(HD children) /\
          (if TL children = [] then read RIP s = word(pc+226)
           else TL(TL children) = [] /\ read RIP s = word(pc+186) /\
                read R8 s = word(FST(HD(TL children))) /\ read R9 s = SND(HD(TL children))))`;;

let ht_ex_map = new_definition
 `ht_ex_map pc d k n children <=>
    n < 65536 /\
    ensures x86
     (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+69) /\
          read RDX s = word d /\ read RCX s = k)
     (ht_ex_emit pc n children)
     (MAYCHANGE [RIP;RAX;RDX;RCX;R8;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_ex_var_spec =
 `!pc a b. a < 2 EXP 31 /\ b < 2 EXP 31 ==>
    ht_ex_map pc 64 (ht_pack 0 a b) 512 [(0,word a);(32,word b)]`;;

let ht_ex_pack_tac tag a b n =
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_ex_map;SOME_FLAGS] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [tag;a;b] HT_UNPACK) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;STRIP_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_ex_emit;HD;TL;FST;SND;NOT_CONS_NIL] THEN
  REWRITE_TAC[HT_GOAL_ZX] THEN
  FIRST_ASSUM (UNDISCH_TAC o concl o check (fun th -> is_eq (concl th) &&
    fst(strip_comb(lhand(concl th))) = `ht_hi31`)) THEN
  ASM_REWRITE_TAC[GSYM ht_lo31;ht_hi31;MULT_CLAUSES;ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[];;

let HT_EX_VAR = prove
 (ht_ex_var_spec,ht_ex_pack_tac `0` `a:num` `b:num` 16);;

let HT_EX_COMB = prove
 (`!pc a b. a < 2 EXP 31 /\ b < 2 EXP 31 ==>
    ht_ex_map pc 64 (ht_pack 2 a b) 514 [(64,word a);(64,word b)]`,
  ht_ex_pack_tac `2` `a:num` `b:num` 17);;

let HT_EX_ABS = prove
 (`!pc a b. a < 2 EXP 31 /\ b < 2 EXP 31 ==>
    ht_ex_map pc 64 (ht_pack 3 a b) 515 [(64,word a);(64,word b)]`,
  ht_ex_pack_tac `3` `a:num` `b:num` 17);;

let HT_EX_EQUAL = prove
 (`!pc b. b < 2 EXP 31 ==>
    ht_ex_map pc 64 (ht_pack 1 0 b) 513 [(32,word b)]`,
  ht_ex_pack_tac `1` `0` `b:num` 19);;

let HT_EX_SELECT = prove
 (`!pc b. b < 2 EXP 31 ==>
    ht_ex_map pc 64 (ht_pack 1 1 b) 520 [(32,word b)]`,
  ht_ex_pack_tac `1` `1` `b:num` 19);;

let HT_EX_BOOL = prove
 (`!pc. ht_ex_map pc 32 (ht_pack 0 0 0) 516 []`,
  ht_ex_pack_tac `0` `0` `0` 14);;

let HT_EX_IND = prove
 (`!pc. ht_ex_map pc 32 (ht_pack 0 0 1) 519 []`,
  ht_ex_pack_tac `0` `0` `1` 14);;

let HT_EX_TYVAR = prove
 (`!pc a. a < 2 EXP 31 ==>
    ht_ex_map pc 32 (ht_pack 1 a 0) 517 [(0,word a)]`,
  ht_ex_pack_tac `1` `a:num` `0` 16);;

let HT_EX_FUN = prove
 (`!pc a b. a < 2 EXP 31 /\ b < 2 EXP 31 ==>
    ht_ex_map pc 32 (ht_pack 2 a b) 518 [(32,word a);(32,word b)]`,
  ht_ex_pack_tac `2` `a:num` `b:num` 16);;

let HT_EX_CHAR = prove
 (`!i c. i < 2 EXP 31 ==>
    word_ushr (ht_symbol_key i (ht_ascii c)) 8 = word i /\
    (word_zx (ht_symbol_key i (ht_ascii c)):byte) = word(ht_ascii c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `c:char` HT_ASCII_BOUND) THEN
  DISCH_TAC THEN REWRITE_TAC[ht_symbol_key;GSYM VAL_EQ;VAL_WORD_USHR;
    VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_64;DIMINDEX_8] THEN
  SUBGOAL_THEN `256 * i + ht_ascii c < 2 EXP 64 /\ i < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `2 EXP 8 = 256`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ;MATCH_MP_TAC MOD_UNIQ] THENL
   [EXISTS_TAC `ht_ascii c`;EXISTS_TAC `i:num`] THEN ASM_ARITH_TAC);;

let ht_ex_last_spec =
 `!pc c. ht_ex_map pc 0 (ht_symbol_key 0 (ht_ascii c)) (256 + ht_ascii c) []`;;

let ht_ex_more_spec =
 `!pc i c. ~(i = 0) /\ i < 2 EXP 31 ==>
   ht_ex_map pc 0 (ht_symbol_key i (ht_ascii c)) (ht_ascii c) [(0,word i)]`;;


let HT_EX_LAST = prove
 (ht_ex_last_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_map;SOME_FLAGS] THEN
  ASSUME_TAC(SPEC `c:char` HT_ASCII_BOUND) THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP (SPECL [`0`;`c:char`] HT_EX_CHAR) (ARITH_RULE `0 < 2 EXP 31`)) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_ex_emit] THEN
  SUBGOAL_THEN `val (ht_symbol_key 0 (ht_ascii c)) MOD 256 = ht_ascii c` SUBST1_TAC THENL
   [ASM_SIMP_TAC[ht_symbol_key;MULT_CLAUSES;ADD_CLAUSES;VAL_WORD;DIMINDEX_64;MOD_LT;
      ARITH_RULE `n < 256 ==> n < 2 EXP 64`];ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_ZX_GEN;VAL_WORD_ADD;VAL_WORD;DIMINDEX_64;DIMINDEX_32;DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 256 ==> n < 4294967296 /\ n < 18446744073709551616 /\
      n + 256 < 4294967296 /\ n + 256 < 18446744073709551616 /\
      256 + n < 18446744073709551616`] THEN ARITH_TAC);;

let HT_EX_MORE = prove
 (ht_ex_more_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_ex_map;SOME_FLAGS] THEN
  ASSUME_TAC(SPEC `c:char` HT_ASCII_BOUND) THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP (SPECL [`i:num`;`c:char`] HT_EX_CHAR) (ASSUME `i < 2 EXP 31`)) THEN
  SUBGOAL_THEN `~(word i:int64 = word 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT;
      ARITH_RULE `n < 2 EXP 31 ==> n < 18446744073709551616`;ARITH];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC (1--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_ex_emit;NOT_CONS_NIL;HD;TL;FST;SND] THEN
  SUBGOAL_THEN `val (ht_symbol_key i (ht_ascii c)) MOD 256 = ht_ascii c` SUBST1_TAC THENL
   [MP_TAC (AP_TERM `val:byte->num` (CONJUNCT2 (MATCH_MP
      (SPECL [`i:num`;`c:char`] HT_EX_CHAR) (ASSUME `i < 2 EXP 31`)))) THEN
    ASM_SIMP_TAC[VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_8;ARITH_RULE `2 EXP 8 = 256`;MOD_LT];ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_EQ_0] THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_ZX_GEN;VAL_WORD;
    DIMINDEX_64;DIMINDEX_32;DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 256 ==> n < 4294967296 /\ n < 18446744073709551616`]);;
