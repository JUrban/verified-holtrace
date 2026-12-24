(* Literal equality cases of R and B in the validator. *)
needs "../outer-proof/equation.ml";;

let ht_rb_mc = define_assert_from_elf "ht_rb_mc" "../rb.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x52;0x74;0x0e;0x48;0x83;
   0xbf;0x98;0x00;0x00;0x00;0x42;0x0f;0x85;0x2c;0x01;0x00;0x00;
   0x48;0x8b;0x97;0xc8;0x00;0x00;0x00;0x48;0x8b;0x8f;0xb0;0x00;
   0x00;0x00;0x4c;0x8b;0x04;0xca;0x49;0x8d;0x40;0x01;0x48;0x39;
   0x44;0xca;0x08;0x0f;0x85;0x08;0x01;0x00;0x00;0x4c;0x8b;0x8f;
   0xb8;0x00;0x00;0x00;0x48;0x8b;0x57;0x78;0x48;0x8b;0x8f;0xa0;
   0x00;0x00;0x00;0x4c;0x8b;0x1c;0xca;0x49;0xc1;0xeb;0x20;0x4b;
   0x8b;0x0c;0xc1;0x48;0x8b;0x04;0xca;0x48;0x8b;0x57;0x40;0x48;
   0xc1;0xe8;0x20;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;0x48;0x8b;
   0x04;0x02;0x49;0x89;0xc2;0x49;0xc1;0xea;0x3e;0x49;0x83;0xfa;
   0x02;0x75;0x58;0x41;0x89;0xc1;0x41;0x81;0xe1;0xff;0xff;0xff;
   0x7f;0x48;0xc1;0xe8;0x1f;0x25;0xff;0xff;0xff;0x7f;0x48;0xff;
   0xc8;0x48;0xc1;0xe0;0x04;0x48;0x8b;0x04;0x02;0x49;0x89;0xc2;
   0x49;0xc1;0xea;0x3e;0x49;0x83;0xfa;0x02;0x75;0x2d;0x41;0x89;
   0xc0;0x41;0x81;0xe0;0xff;0xff;0xff;0x7f;0x48;0xc1;0xe8;0x1f;
   0x25;0xff;0xff;0xff;0x7f;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;
   0x48;0x8b;0x04;0x02;0x48;0xc1;0xe8;0x1f;0x41;0xba;0x00;0x00;
   0x00;0x80;0x4c;0x39;0xd0;0x74;0x03;0x31;0xc0;0xc3;0x4d;0x39;
   0xd8;0x75;0x66;0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x52;0x75;
   0x07;0x4d;0x39;0xc1;0x75;0x57;0xeb;0x4f;0x4c;0x89;0xc0;0x48;
   0xff;0xc8;0x48;0xc1;0xe0;0x04;0x48;0x8b;0x04;0x02;0x49;0x89;
   0xc2;0x49;0xc1;0xea;0x3e;0x49;0x83;0xfa;0x02;0x75;0x3a;0x41;
   0x89;0xc0;0x41;0x81;0xe0;0xff;0xff;0xff;0x7f;0x48;0xc1;0xe8;
   0x1f;0x25;0xff;0xff;0xff;0x7f;0x48;0xff;0xc8;0x48;0xc1;0xe0;
   0x04;0x41;0xba;0x03;0x00;0x00;0x00;0x49;0xc1;0xe2;0x1f;0x4d;
   0x01;0xc2;0x49;0xc1;0xe2;0x1f;0x4d;0x01;0xca;0x4c;0x39;0x14;
   0x02;0x75;0x06;0xb8;0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;0xc3] );;

let HT_RB_EXEC = X86_MK_EXEC_RULE ht_rb_mc;;

let HT_RB_EQUATION = BYTES_LOADED_SUBPROGRAM_RULE ht_rb_mc ht_equation_mc 95;;

let ht_rb_route_spec =
 `!pc ctx op. ensures x86
     (\s. bytes_loaded s (word pc) ht_rb_mc /\ read RIP s = word pc /\
          read RDI s = ctx /\ read (memory :> bytes64 (word_add ctx (word 152))) s = op)
     (\s. read RIP s = word(pc + (if op = word 82 \/ op = word 66 then 24 else 324)))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_rb_shape_spec =
 `!pc ctx ends n start stop.
    n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_rb_mc /\ read RIP s = word(pc + 24) /\
          read RDI s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          ht_boundary ends n s = start /\ ht_boundary ends (n+1) s = stop)
     (\s. if stop = word_add start (word 1)
          then read RIP s = word(pc + 57) /\ read R8 s = start
          else read RIP s = word(pc + 321))
     (MAYCHANGE [RIP;RAX;RDX;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_rb_load_spec =
 `!pc ctx cells slots mb start left w pos packed.
    start < 2 EXP 64 /\ left < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_rb_mc /\ read RIP s = word(pc + 57) /\
          read RDI s = ctx /\ read R8 s = word start /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word left /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 (word_add slots (word(8*left)))) s = w /\
          read (memory :> bytes64 (word_add cells (word(8*start)))) s = pos /\
          read (memory :> bytes64 (word_add slots (word(8*val pos)))) s = packed)
     (\s. read RIP s = word(pc + 95) /\ read RDX s = mb /\
          read R11 s = word_ushr w 32 /\ read RAX s = packed)
     (MAYCHANGE [RIP;RAX;RDX;RCX;R9;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;


let HT_RB_ROUTE = prove
 (ht_rb_route_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_RB_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `op:int64 = word 82` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_RB_EXEC [2] THENL [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_RB_EXEC [3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `op:int64 = word 66` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_RB_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let HT_RB_SHAPE = prove
 (ht_rb_shape_spec,
  REWRITE_TAC[SOME_FLAGS;ht_boundary;ARITH_RULE `8*(n+1)=8*n+8`] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_RB_EXEC (1--5) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `stop:int64 = word_add start (word 1)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_RB_EXEC [6] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_RB_LOAD = prove
 (ht_rb_load_spec,
  REWRITE_TAC[SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word start:int64) = start /\ val(word left:int64) = left`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_RB_EXEC (1--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_RB_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_rb_mc /\ read RIP s = word(pc + 321) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_RB_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_abs_word = new_definition
 `ht_abs_word (v:int64) b =
     word_add (word_shl (word_add (word_shl (word 3) 31) v) 31) b`;;

let ht_rb_test = new_definition
 `ht_rb_test (op:int64) id lhs rhs (red:int64) fn <=>
     lhs = id /\ (if op = word 82 then rhs = id
         else word_ushr red 62 = word 2 /\ fn = ht_abs_word (ht_lo31 red) rhs)`;;

let ht_rb_finish_spec =
 `!pc stack ctx ra mb op id lhs rhs red fn. ensures x86
     (\s. bytes_loaded s (word pc) ht_rb_mc /\ read RIP s = word(pc+214) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read (memory :> bytes64 (word_add ctx (word 152))) s = op /\
          read RDX s = mb /\ read R11 s = id /\ read R8 s = lhs /\ read R9 s = rhs /\
          read (memory :> bytes64 (ht_key_addr mb id)) s = red /\
          read (memory :> bytes64 (ht_key_addr mb (ht_hi31 red))) s = fn)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = (if ht_rb_test op id lhs rhs red fn then word 1 else word 0))
     (MAYCHANGE [RIP;RSP;RAX;R8;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_rb_branch_tac i cond =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC (rand(concl(REWRITE_CONV[ht_lo31;ht_abs_word] cond))) THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_RB_EXEC [i] THENL
   [ALL_TAC; X86_STEPS_TAC HT_RB_EXEC [i+1;i+2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_rb_test;ht_lo31;ht_abs_word]];;

let HT_RB_FINISH = prove
 (ht_rb_finish_spec,
  REWRITE_TAC[SOME_FLAGS;ht_key_addr;ht_hi31;ht_lo31] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_RB_EXEC [1] THEN
  ht_rb_branch_tac 2 `lhs:int64 = id` THEN
  X86_STEPS_TAC HT_RB_EXEC [3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `op:int64 = word 82` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_RB_EXEC [4] THENL
   [X86_STEPS_TAC HT_RB_EXEC [5] THEN
    ht_rb_branch_tac 6 `rhs:int64 = id` THEN
    X86_STEPS_TAC HT_RB_EXEC [7;8;9] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_rb_test];ALL_TAC] THEN
  X86_STEPS_TAC HT_RB_EXEC (5--11) THEN
  ht_rb_branch_tac 12 `word_ushr (red:int64) 62 = word 2` THEN
  X86_STEPS_TAC HT_RB_EXEC (13--24) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_GOAL_ZX;SYM (WORD_REDUCE_CONV `word_shl (word 3:int64) 31`)]) THEN
  ht_rb_branch_tac 25 `fn = ht_abs_word (ht_lo31 red) rhs` THEN
  X86_STEPS_TAC HT_RB_EXEC [26;27] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_rb_test;ht_lo31;ht_abs_word]);;
