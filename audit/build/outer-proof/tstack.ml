(* The pending left child of an application is a term. The pending
   left child of an abstraction or function type is a type. *)
needs "../outer-proof/tlookup.ml";;

let ht_tm_push_spec =
 `!pc w d x y lhs rhs. d < 393216 /\ (rhs ==> lhs) /\
    nonoverlapping (word pc,616) (ht_cell w d,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tmatch_mc /\
          read RIP s = word(pc + (if rhs then 464 else if lhs then 311 else 239)) /\
          read R14 s = word d /\ read R15 s = w /\ read R9 s = x /\ read R10 s = y /\
          read R11 s = x /\ read RAX s = y)
     (\s. read RIP s = word(pc + (if rhs then 369 else 16)) /\ read R14 s = word(SUC d) /\
          read R9 s = ht_lo31 x /\ read R10 s = ht_lo31 y /\
          read (memory :> bytes64 (ht_cell w d)) s =
             ht_pack (if lhs then 1 else 0) (val(ht_hi31 x)) (val(ht_hi31 y)))
     (ht_sm_push_frame w d)`;;

let ht_tm_pop_frame = new_definition
 `ht_tm_pop_frame = MAYCHANGE [RIP;R9;R10;R11;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_tm_pop_spec =
 `!pc w d x y lhs. d < 393216 /\ val(x:int64) < 2 EXP 31 /\ val(y:int64) < 2 EXP 31 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tmatch_mc /\ read RIP s = word(pc+556) /\
          read R14 s = word(SUC d) /\ read R15 s = w /\
          read (memory :> bytes64 (ht_cell w d)) s =
            ht_pack (if lhs then 1 else 0) (val x) (val y))
     (\s. read RIP s = word(pc + (if lhs then 369 else 16)) /\ read R14 s = word d /\
          read R9 s = x /\ read R10 s = y)
     ht_tm_pop_frame`;;

let HT_TM_MARK = prove
 (`!x y:int64. val x < 2 EXP 31 /\ val y < 2 EXP 31 ==>
    word_or (word_add (word_shl x 31) y) (word 4611686018427387904) =
    word_add (word_add (word_shl x 31) y) (word 4611686018427387904)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC WORD_ADD_OR THEN
  REWRITE_TAC[GSYM (NUM_REDUCE_CONV `2 EXP 62`);GSYM VAL_EQ_0;VAL_WORD_AND_POW2;BIT_VAL] THEN
  SUBGOAL_THEN `val(word_add (word_shl x 31) (y:int64)) DIV 2 EXP 62 = 0` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_LT THEN REWRITE_TAC[VAL_WORD_ADD;VAL_WORD_SHL;DIMINDEX_64] THEN
    ASM_ARITH_TAC;REWRITE_TAC[ODD;BITVAL_CLAUSES;MULT_CLAUSES]]);;

let HT_TM_TAG = prove
 (`!x y. word_or (word_add (word_shl (ht_hi31 x) 31) (ht_hi31 y)) (word 4611686018427387904) =
    word_add (word_add (word_shl (ht_hi31 x) 31) (ht_hi31 y)) (word 4611686018427387904)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HT_TM_MARK THEN
  REWRITE_TAC[ht_hi31;HT_LO31] THEN ARITH_TAC);;


let HT_TM_PUSH = prove
 (ht_tm_push_spec,
  REWRITE_TAC[ht_sm_push_frame;SOME_FLAGS;ht_cell;ht_hi31;ht_lo31] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  (ASM_CASES_TAC `lhs:bool` THEN ASM_CASES_TAC `rhs:bool` THEN
   TRY (UNDISCH_TAC `rhs ==> lhs` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0") THENL
   [X86_STEPS_TAC HT_TMATCH_EXEC (1--12);
    X86_STEPS_TAC HT_TMATCH_EXEC (1--12);
    X86_STEPS_TAC HT_TMATCH_EXEC (1--11)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD;ht_pack;WORD_MUL;WORD_VAL] THEN
  REWRITE_TAC[REWRITE_RULE[ht_hi31;ht_lo31] HT_TM_TAG] THEN CONV_TAC WORD_RULE);;

let HT_TM_POP = prove
 (ht_tm_pop_spec,
  REWRITE_TAC[ht_tm_pop_frame;SOME_FLAGS;ht_cell] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d /\ ~(word(SUC d):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `d < 393216 ==> d < 2 EXP 64 /\ SUC d < 2 EXP 64`] THEN
    ARITH_TAC;ALL_TAC] THEN
  (BOOL_CASES_TAC `lhs:bool` THEN REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TMATCH_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN
  X86_STEPS_TAC HT_TMATCH_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ADD1;WORD_RULE
    `word_sub (word(d+1)) (word 1):int64 = word d`]) THEN
  X86_STEPS_TAC HT_TMATCH_EXEC (4--10) THEN
  let tag k =
    CONJUNCT1(MATCH_MP (SPECL [k;`val(x:int64)`;`val(y:int64)`] HT_UNPACK)
      (CONJ (ARITH_RULE (list_mk_comb(`(<):num->num->bool`,[k;`4`])))
        (CONJ (ASSUME `val(x:int64) < 2 EXP 31`) (ASSUME `val(y:int64) < 2 EXP 31`)))) in
  RULE_ASSUM_TAC (REWRITE_RULE[tag `0`;tag `1`;VAL_WORD_0;VAL_WORD_1;ARITH_RULE `~(1 = 0)`]) THEN
  X86_STEPS_TAC HT_TMATCH_EXEC [11]) THENL
   [ALL_TAC;X86_STEPS_TAC HT_TMATCH_EXEC [12]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM ht_lo31;GSYM ht_hi31] THEN
  ASM_SIMP_TAC[HT_UNPACK;ARITH_RULE `0 < 4`;ARITH_RULE `1 < 4`;WORD_VAL]);;
