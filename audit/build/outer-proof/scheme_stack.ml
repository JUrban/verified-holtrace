(* The pending domains and the assignments occupy disjoint halves
   of the 48 KiB work area. Each store changes just one word. *)
needs "../outer-proof/scheme_lookup.ml";;

let ht_poly_write = new_definition
 `ht_poly_write p r =
    MAYCHANGE [RIP;RSI;RDX;R8;R9;r] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 p]`;;

let ht_poly_push_spec =
 `!pc w d x y. d < 196608 /\ nonoverlapping (word pc,300) (ht_cell w d,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RIP s = word(pc+119) /\
          read R14 s = word d /\ read R15 s = w /\ read R8 s = x /\ read R9 s = y)
     (\s. ht_poly_go pc 27 (ht_lo31 x) (ht_lo31 y) s /\ read R14 s = word(SUC d) /\
          read (memory :> bytes64 (ht_cell w d)) s =
             ht_pack 0 (val(ht_hi31 x)) (val(ht_hi31 y)))
     (ht_poly_write (ht_cell w d) R14)`;;

let HT_POLY_PUSH = prove
 (ht_poly_push_spec,
  REWRITE_TAC[ht_poly_go;ht_poly_write;SOME_FLAGS;ht_cell;ht_hi31;ht_lo31] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCHEME_EXEC (1--13) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD;ht_pack;WORD_MUL;WORD_VAL] THEN
  CONV_TAC WORD_RULE);;

let ht_poly_pop_frame = new_definition
 `ht_poly_pop_frame = MAYCHANGE [RIP;RSI;RDX;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_poly_pop_spec =
 `!pc w d i. d < 196608 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RIP s = word(pc+261) /\
          read R14 s = word(SUC d) /\ read R15 s = w /\
          read (memory :> bytes64 (ht_cell w d)) s = i)
     (\s. ht_poly_go pc 27 (word_ushr i 31) (ht_lo31 i) s /\ read R14 s = word d)
     ht_poly_pop_frame`;;

let HT_POLY_POP = prove
 (ht_poly_pop_spec,
  REWRITE_TAC[ht_poly_pop_frame;ht_poly_go;SOME_FLAGS;ht_cell;ht_lo31] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d /\ ~(word(SUC d):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `d < 196608 ==> d < 2 EXP 64 /\ SUC d < 2 EXP 64`] THEN
    ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCHEME_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN
  X86_STEPS_TAC HT_SCHEME_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ADD1;WORD_RULE
    `word_sub (word(d+1)) (word 1):int64 = word d`]) THEN
  X86_STEPS_TAC HT_SCHEME_EXEC (4--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_POLY_END = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RIP s = word(pc+261) /\
          read R14 s = word 0)
     (\s. read RIP s = word(pc+294)) ht_poly_ro`,
  REWRITE_TAC[ht_poly_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCHEME_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_POLY_FULL = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RIP s = word(pc+218) /\
          read RCX s = word 196608)
     (\s. read RIP s = word(pc+291)) ht_poly_ro`,
  REWRITE_TAC[ht_poly_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCHEME_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_poly_add_spec =
 `!pc p n a b. n < 196608 /\ nonoverlapping (word pc,300) (p,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ ht_poly_go pc 218 a b s /\
          read RAX s = p /\ read RCX s = word n)
     (\s. read RIP s = word(pc+261) /\ read RCX s = word(SUC n) /\
          read (memory :> bytes64 p) s = ht_pack 0 (val a) (val b))
     (ht_poly_write p RCX)`;;

let HT_POLY_ADD = prove
 (ht_poly_add_spec,
  REWRITE_TAC[ht_poly_go;ht_poly_write;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCHEME_EXEC [1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `n < 196608`]) THEN
  X86_STEPS_TAC HT_SCHEME_EXEC (2--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD;ht_pack;WORD_MUL;WORD_VAL] THEN
  CONV_TAC WORD_RULE);;
