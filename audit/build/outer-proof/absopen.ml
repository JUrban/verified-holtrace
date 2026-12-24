(* The conditional ABS precheck precedes the projection pass. *)
needs "../outer-proof/visit_run.ml";;
needs "../outer-proof/triple.ml";;

let ht_absopen_mc = define_assert_from_elf "ht_absopen_mc" "../absopen.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x46;0x0f;0x85;0xe3;0x00;
   0x00;0x00;0x4c;0x8b;0x57;0x78;0x4c;0x8b;0x9f;0xa0;0x00;0x00;
   0x00;0x4f;0x8b;0x1c;0xda;0x49;0xc1;0xeb;0x20;0x48;0x8b;0x57;
   0x40;0x4c;0x89;0xd8;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;0x48;
   0x8b;0x04;0x02;0x48;0xc1;0xe8;0x3e;0x75;0x29;0x48;0x8b;0x87;
   0xc8;0x00;0x00;0x00;0x4c;0x8b;0x87;0xa8;0x00;0x00;0x00;0x4c;
   0x8b;0x8f;0xb8;0x00;0x00;0x00;0x4a;0x8b;0x34;0xc0;0x4a;0x8b;
   0x4c;0xc0;0x08;0x49;0x8d;0x34;0xf1;0x49;0x8d;0x4c;0xc9;0xf8;
   0xeb;0x03;0x31;0xc0;0xc3]);;

let HT_ABSOPEN_EXEC = X86_MK_EXEC_RULE ht_absopen_mc;;

let ht_free_mc = new_definition
 `ht_free_mc = APPEND ht_absopen_mc ht_visit_mc`;;

let HT_FREE_LENGTH = prove
 (`LENGTH ht_free_mc = 241`,
  REWRITE_TAC[ht_free_mc;LENGTH_APPEND;fst HT_ABSOPEN_EXEC;fst HT_VISIT_EXEC] THEN ARITH_TAC);;

let HT_ABSOPEN_SKIP = prove
 (`!pc ctx k. ~(k = word 70) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_absopen_mc /\ read RIP s = word pc /\ read RDI s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = k)
     (\s. read RIP s = word(pc+241))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ABSOPEN_EXEC [1] THEN RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  X86_STEPS_TAC HT_ABSOPEN_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_absopen_frame = new_definition
 `ht_absopen_frame = MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RSI;R8;R9;R10;R11] ,,
                      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_absopen_spec =
 `!pc stack ctx ra slots base cells ends i j u v x k.
    i < 2 EXP 64 /\ j < 2 EXP 64 /\ u < 2 EXP 61 /\ v < 2 EXP 61 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_absopen_mc /\ read RIP s = word pc /\ read RDI s = ctx /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = base /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = word 70 /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word i /\
          read (memory :> bytes64 (word_add ctx (word 168))) s = word j /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (ht_cell slots i)) s = x /\
          read (memory :> bytes64 (ht_key_addr base (word_ushr x 32))) s = k /\
          read (memory :> bytes64 (ht_cell ends j)) s = word u /\
          read (memory :> bytes64 (ht_cell ends (SUC j))) s = word(v+1))
     (\s. if word_ushr k 62 = word 0 then
            read RIP s = word(pc+101) /\ read RSP s = stack /\
            read R10 s = slots /\ read R11 s = word_ushr x 32 /\ read RDX s = base /\
            read RSI s = ht_cell cells u /\ read RCX s = ht_cell cells v
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_absopen_frame`;;

let HT_ABSOPEN = prove
 (ht_absopen_spec,
  REWRITE_TAC[ht_cell;ht_absopen_frame;SOME_FLAGS;ht_key_addr;ARITH_RULE `8*SUC x=8*x+8`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word i:int64) = i /\ val(word j:int64) = j /\ val(word u:int64) = u`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`cells:int64`;`v:num`] (REWRITE_RULE[ht_cell] HT_TRIPLE_ADDR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th]))] THEN
  X86_STEPS_TAC HT_ABSOPEN_EXEC (1--12) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN ASM_CASES_TAC `word_ushr (k:int64) 62 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_ABSOPEN_EXEC [13] THENL
   [X86_STEPS_TAC HT_ABSOPEN_EXEC (14--21);X86_STEPS_TAC HT_ABSOPEN_EXEC [14;15]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[ht_cell] HT_TRIPLE_ADDR) THEN ASM_REWRITE_TAC[]);;
