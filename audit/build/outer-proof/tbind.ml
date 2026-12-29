(* Resolve and validate type bindings in wire order. *)
needs "../outer-proof/sbind_loop.ml";;
needs "../outer-proof/treturn.ml";;

let ht_tbind_mc = define_assert_from_elf "ht_tbind_mc" "../tbind.o"
 ([0x49;0x89;0xd2;0x49;0x89;0xcb;0x4d;0x85;0xdb;0x74;0x3a;0x49;
   0x8b;0x02;0x4d;0x8b;0x72;0x08;0x48;0x8b;0x04;0xc6;0x4e;0x8b;
   0x34;0xf6;0x49;0x89;0xc7;0x49;0xff;0xcf;0x49;0xc1;0xe7;0x04;
   0x4e;0x8b;0x3c;0x3f;0x49;0xc1;0xef;0x3e;0x49;0x83;0xff;0x01;
   0x75;0x10;0x49;0x89;0x02;0x4d;0x89;0x72;0x08;0x49;0x83;0xc2;
   0x10;0x49;0xff;0xcb;0xeb;0xc4;0x31;0xc0;0xc3]);;

let HT_TBIND_EXEC = X86_MK_EXEC_RULE ht_tbind_mc;;

let ht_tb_read_spec =
 `!pc tb slots p n i j x y key.
    n < 2 EXP 64 - 1 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tbind_mc /\ read RIP s = word(pc+6) /\
          read RDI s = tb /\ read RSI s = slots /\
          read R10 s = p /\ read R11 s = word(SUC n) /\
          read (memory :> bytes64 p) s = i /\
          read (memory :> bytes64 (word_add p (word 8))) s = j /\
          read (memory :> bytes64 (ht_cell slots (val i))) s = x /\
          read (memory :> bytes64 (ht_cell slots (val j))) s = y /\
          read (memory :> bytes64 (ht_key_addr tb x)) s = key)
     (\s. if word_ushr key 62 = word 1
          then read RIP s = word(pc+50) /\ read RAX s = x /\ read R14 s = y
          else read RIP s = word(pc+66))
     ht_sb_ro`;;

let ht_tb_write_spec =
 `!pc p n x y. nonoverlapping (word pc,69) (p,16) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tbind_mc /\ read RIP s = word(pc+50) /\
          read R10 s = p /\ read R11 s = word(SUC n) /\ read RAX s = x /\ read R14 s = y)
     (\s. read RIP s = word(pc+6) /\ read R10 s = word_add p (word 16) /\ read R11 s = word n /\
          read (memory :> bytes64 p) s = x /\
          read (memory :> bytes64 (word_add p (word 8))) s = y)
     (ht_sb_write_frame p)`;;

let HT_TB_READ = prove
 (ht_tb_read_spec,
  REWRITE_TAC[ht_sb_ro;SOME_FLAGS;ht_cell;ht_key_addr] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word(SUC n):int64) = SUC n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TBIND_EXEC [1] THEN
  UNDISCH_THEN `val(word(SUC n):int64) = SUC n` (fun th ->
    RULE_ASSUM_TAC (REWRITE_RULE[th;NOT_SUC])) THEN
  X86_STEPS_TAC HT_TBIND_EXEC (2--12) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC `word_ushr (key:int64) 62 = word 1` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_TBIND_EXEC [13] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TB_WRITE = prove
 (ht_tb_write_spec,
  REWRITE_TAC[ht_sb_write_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TBIND_EXEC (1--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;
    WORD_RULE `word_sub (word(n+1)) (word 1):int64 = word n`]);;

let HT_TB_OPEN = prove
 (`!pc p n. ensures x86
     (\s. bytes_loaded s (word pc) ht_tbind_mc /\ read RIP s = word pc /\
          read RDX s = p /\ read RCX s = n)
     (\s. read RIP s = word(pc+6) /\ read R10 s = p /\ read R11 s = n)
     ht_sb_open_frame`,
  REWRITE_TAC[ht_sb_open_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TBIND_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TB_EMPTY = prove
 (`!pc bits. ensures x86
     (\s. bytes_loaded s (word pc) ht_tbind_mc /\ read RIP s = word(pc+6) /\
          read R11 s = word 0 /\ read R8 s = bits)
     (\s. read RIP s = word(pc+69) /\ read R8 s = bits)
     ht_sb_ro`,
  REWRITE_TAC[ht_sb_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TBIND_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TB_BAD = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_tbind_mc /\ read RIP s = word(pc+66) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TBIND_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
