(* The input cursor and dictionary lookup advance together. Each
   iteration consumes one complete uint16 token before reading a node. *)
needs "../outer-proof/expect_graph.ml";;

let HT_EX_BEGIN = prove
 (`!pc ctx stack packed ptr n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read RDI s = ctx /\ read RAX s = packed /\
          read (memory :> bytes64 (word_add ctx (word 352))) s = ptr /\
          read (memory :> bytes64 (word_add ctx (word 360))) s = word n)
     (\s. read RIP s = word(pc+34) /\ read RAX s = word_ushr packed 32 /\
          read RDX s = word 64 /\ read RSI s = ptr /\ read R11 s = word n /\
          read R14 s = word 0 /\ read R15 s = ht_visit_area stack)
     (MAYCHANGE [RIP;RAX;RDX;RSI;R11;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS;ht_visit_area] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let HT_EX_EMPTY = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+34) /\
          read R11 s = word 0)
     (\s. read RIP s = word(pc+306))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_EXPECT_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_ex_load_spec =
 `!pc ctx d i k base ptr w n. SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+34) /\
          read RDI s = ctx /\ read RDX s = word d /\ read RAX s = i /\
          read RSI s = ptr /\ read R11 s = word(SUC n) /\
          read (memory :> bytes16 ptr) s = w /\
          read (memory :> bytes64 (word_add ctx (word(1 * val(word d:int64))))) s = base /\
          read (memory :> bytes64 (ht_key_addr base i)) s = k)
     (\s. read RIP s = word(pc+69) /\ read R10 s = word_zx w /\
          read RSI s = word_add ptr (word 2) /\ read R11 s = word n /\ read RCX s = k)
     (MAYCHANGE [RIP;RAX;R8;R10;R11;RSI;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_EX_LOAD_RAW = prove
 (ht_ex_load_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_key_addr;SOME_FLAGS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(val(word(SUC n):int64) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC (1--9) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD1;WORD_ADD] THEN CONV_TAC WORD_BLAST);;

let HT_EX_LOAD = REWRITE_RULE[MULT_CLAUSES;WORD_VAL] HT_EX_LOAD_RAW;;
