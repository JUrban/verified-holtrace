(* Private claim staging and publication after the validator returns. *)
needs "../outer-proof/claims.ml";;

let ht_claims_mc = define_assert_from_elf "ht_claims_mc" "../claims.o"
 ([0x48;0x85;0xd2;0x0f;0x84;0xb7;0x00;0x00;0x00;0x48;0x83;0xfa;
   0x74;0x0f;0x85;0xcb;0x00;0x00;0x00;0x48;0x83;0xbb;0x98;0x00;
   0x00;0x00;0x00;0x0f;0x84;0xbd;0x00;0x00;0x00;0x48;0x8b;0x83;
   0xb0;0x00;0x00;0x00;0x48;0x3b;0x83;0xd0;0x00;0x00;0x00;0x0f;
   0x83;0xa9;0x00;0x00;0x00;0x48;0x8b;0x93;0xc8;0x00;0x00;0x00;
   0x48;0x8b;0x04;0xc2;0x4c;0x8b;0x8b;0xc0;0x00;0x00;0x00;0x49;
   0x29;0xc1;0x0f;0x86;0x8e;0x00;0x00;0x00;0x4c;0x8b;0x83;0xb8;
   0x00;0x00;0x00;0x4d;0x8d;0x04;0xc0;0x48;0x8b;0x8b;0x80;0x00;
   0x00;0x00;0x48;0x8b;0x93;0x90;0x00;0x00;0x00;0x50;0xe8;0x72;
   0x00;0x00;0x00;0x59;0x48;0x83;0xf8;0xff;0x74;0x68;0x48;0x85;
   0xc0;0x74;0x63;0x48;0x01;0xc8;0x48;0x8b;0x8b;0xb0;0x00;0x00;
   0x00;0x48;0x8b;0x93;0xc8;0x00;0x00;0x00;0x48;0x89;0x44;0xca;
   0x08;0x48;0x89;0xdf;0xbe;0x01;0x00;0x00;0x00;0x51;0xe8;0xd9;
   0x01;0x00;0x00;0x59;0x48;0x85;0xc0;0x74;0x39;0x48;0xff;0xc1;
   0x48;0x89;0x8b;0xb0;0x00;0x00;0x00;0x48;0xc7;0x83;0x98;0x00;
   0x00;0x00;0x00;0x00;0x00;0x00;0xb8;0x01;0x00;0x00;0x00;0xc3;
   0x48;0x83;0xbb;0x98;0x00;0x00;0x00;0x00;0x75;0x14;0x48;0x83;
   0xbb;0xb0;0x00;0x00;0x00;0x00;0x74;0x0a;0x48;0x89;0xdf;0x31;
   0xf6;0xe9;0x9a;0x01;0x00;0x00;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_sequence_mc))));;

let HT_CLAIMS_EXEC = X86_MK_EXEC_RULE ht_claims_mc;;

let ht_claims_entry_spec =
 `!k pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word pc /\ read RDX s = k)
     (\s. read RIP s = word(pc + (if k = word 0 then 192
                                  else if k = word 116 then 19 else 222)))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_claims_end_spec =
 `!pc ctx pending n. ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word(pc + 192) /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = pending /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = n)
     (\s. if pending = word 0 /\ ~(n = word 0)
          then read RIP s = word(pc + 632) /\ read RDI s = ctx /\ read RSI s = word 0
          else read RIP s = word(pc + 222))
     (MAYCHANGE [RIP;RDI;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_CLAIMS_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\ read RIP s = word (pc+222) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CLAIMS_ENTRY = prove
 (ht_claims_entry_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC `k:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [2] THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `k:int64 = word 116` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CLAIMS_END = prove
 (ht_claims_end_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC `pending:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [2] THENL
   [ALL_TAC;ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `n:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [4] THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC (5--7) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_claims_publish_spec =
 `!pc stack ctx n v ra.
    nonoverlapping (ctx,216) (word pc,LENGTH ht_claims_mc) /\
    nonoverlapping (ctx,216) (word_sub stack (word 8),16)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word(pc + 159) /\ read RSP s = word_sub stack (word 8) /\
          read RBX s = ctx /\ read RAX s = v /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = n /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (if v = word 0 then read RAX s = word 0
           else read RAX s = word 1 /\
                read (memory :> bytes64 (word_add ctx (word 152))) s = word 0 /\
                read (memory :> bytes64 (word_add ctx (word 176))) s = word_add n (word 1)))
     (MAYCHANGE [RIP;RSP;RAX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_add ctx (word 152));
                 memory :> bytes64 (word_add ctx (word 176))])`;;

let HT_CLAIMS_PUBLISH = prove
 (ht_claims_publish_spec,
  REWRITE_TAC[SOME_FLAGS;fst HT_CLAIMS_EXEC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [1;2] THEN HT_PAIR_STACK_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN ASM_CASES_TAC `v:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [3] THENL
   [X86_STEPS_TAC HT_CLAIMS_EXEC [4;5];
    X86_STEPS_TAC HT_CLAIMS_EXEC (4--8)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_claims_space_spec =
 `!pc ctx pending n limit cells ends used room nm tbl.
    n < 2 EXP 64 /\ limit < 2 EXP 64 /\ used < 2 EXP 64 /\ room < 2 EXP 64
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word(pc + 19) /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = pending /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
          ht_boundary ends n s = word used)
     (\s. if ~(pending = word 0) /\ n < limit /\ used < room
          then read RIP s = word(pc + 105) /\ read RAX s = word used /\
               read RDX s = tbl /\ read RCX s = word nm /\
               read R8 s = word_add cells (word(8*used)) /\ read R9 s = word(room-used)
          else read RIP s = word(pc + 222))
     (MAYCHANGE [RIP;RAX;RDX;RCX;R8;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_CLAIMS_SPACE = prove
 (ht_claims_space_spec,
  REWRITE_TAC[SOME_FLAGS;ht_boundary] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ;VAL_EQ_0;WORD_SUB_0]) THEN
  ASM_CASES_TAC `pending:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [2] THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [3;4] THEN
  SUBGOAL_THEN `val(word n:int64) = n /\ val(word limit:int64) = limit /\
                val(word room:int64) = room /\ val(word used:int64) = used`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ASM_CASES_TAC `n < limit` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [5] THENL
   [ALL_TAC;ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC (6--9) THEN
  SUBGOAL_THEN `(val (word_sub (word room) (word used):int64) = 0 <=> room = used)`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0];ALL_TAC] THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [10] THEN
  ASM_CASES_TAC `used < room` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `m < n \/ m = n <=> ~(n < m)`;th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_CLAIMS_EXEC (11--14);ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB2;LT_IMP_LE]);;

let ht_claims_decode_spec =
 `!bs a tbl n base cap pc stack used.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\ cap <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 96),96))
      [(word pc,LENGTH ht_claims_mc);(a,LENGTH bs);(tbl,512)] /\
    ALL (nonoverlapping (base,8*cap))
      [(word pc,LENGTH ht_claims_mc);(a,LENGTH bs);(tbl,512);(word_sub stack (word 96),104)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_claims_mc /\ read RIP s = word(pc+105) /\
           read RSP s = stack /\ read RAX s = word used /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word n;base;word cap] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = word(pc+112) /\ read RSP s = stack /\ read RCX s = word used /\
           ht_series_result base (ht_series_out n cap [] (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 96),96);
                  memory :> bytes(base,8*cap)])`;;

let HT_CLAIMS_DECODE = prove
 (ht_claims_decode_spec,
  REWRITE_TAC[ALL;fst HT_CLAIMS_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [1;2] THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_claims_mc,HT_CLAIMS_EXEC,225,ht_sequence_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SEQUENCE_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;`base:int64`;`cap:num`;
    `pc+225`;`word_sub stack (word 16):int64`;`word(pc+111):int64`] 3 THEN
  HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_series_result base (ht_series_out n cap [] (MAP val (bs:byte list))) s3` THEN
  MP_TAC(ISPEC `ht_series_out n cap [] (MAP val (bs:byte list))` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `ws:int64 list` SUBST1_TAC)) THEN
  REWRITE_TAC[ht_series_result;ht_arena] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [4] THEN HT_PAIR_STACK_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 96);;

let ht_claims_length_spec =
 `!pc len. ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word(pc + 112) /\ read RAX s = len)
     (\s. read RIP s = word(pc + (if len = word 18446744073709551615 \/ len = word 0
                                  then 222 else 123)))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_claims_ready_spec =
 `!pc stack ctx ends n used count.
    n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 16),16))
        [(word pc,LENGTH ht_claims_mc);(word_add ends (word(8*SUC n)),8)] /\
    nonoverlapping (word_add ends (word(8*SUC n)),8) (word pc,LENGTH ht_claims_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word(pc + 123) /\ read RSP s = stack /\ read RBX s = ctx /\
          read RCX s = word used /\ read RAX s = word count /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends)
     (\s. read RIP s = word(pc + 632) /\ read RSP s = word_sub stack (word 16) /\
          read RDI s = ctx /\ read RSI s = word 1 /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+159) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word n /\
          ht_boundary ends (SUC n) s = word(used+count))
     (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 16),16)] ,,
       MAYCHANGE [memory :> bytes64 (word_add ends (word(8*SUC n)))])`;;

let HT_CLAIMS_LENGTH = prove
 (ht_claims_length_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC `len:int64 = word 18446744073709551615` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [2] THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC `len:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CLAIMS_READY = prove
 (ht_claims_ready_spec,
  REWRITE_TAC[ht_boundary;SOME_FLAGS;ALL;fst HT_CLAIMS_EXEC;
              ARITH_RULE `8*SUC n = 8*n+8`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  X86_STEPS_TAC HT_CLAIMS_EXEC (1--8) THEN HT_PAIR_STACK_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD;ADD_SYM] THEN ht_wrap_frame_tac 16);;
