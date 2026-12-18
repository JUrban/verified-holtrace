(* Build empty-environment projections for a prefix of the named dictionary. *)
needs "../../proof/close_verify.ml";;
needs "../../proof/merge.ml";;

let ht_project_mc = define_assert_from_elf "ht_project_mc" "../project.o"
 ([0x53;0x41;0x54;0x41;0x55;0x49;0x89;0xf4;0x48;0x8b;0x5f;0x30;
   0x4c;0x39;0xe3;0x0f;0x83;0xee;0x00;0x00;0x00;0x4c;0x8b;0x4f;
   0x38;0x48;0x89;0xd8;0x48;0xc1;0xe0;0x04;0x49;0x8b;0x34;0x01;
   0x49;0x89;0xf2;0x49;0xc1;0xea;0x3e;0x4d;0x85;0xd2;0x0f;0x84;
   0x9c;0x00;0x00;0x00;0x31;0xd2;0x49;0x83;0xfa;0x01;0x0f;0x84;
   0xa2;0x00;0x00;0x00;0x4c;0x8b;0x47;0x28;0x89;0xf0;0x25;0xff;
   0xff;0xff;0x7f;0x39;0xd8;0x0f;0x87;0xac;0x00;0x00;0x00;0x41;
   0x8b;0x04;0x80;0x48;0xc1;0xee;0x1f;0x81;0xe6;0xff;0xff;0xff;
   0x7f;0x39;0xde;0x0f;0x87;0x96;0x00;0x00;0x00;0x49;0x83;0xfa;
   0x03;0x74;0x17;0x41;0x8b;0x34;0xb0;0x4c;0x8b;0x4f;0x20;0x41;
   0x8b;0x14;0xb1;0x41;0x0b;0x14;0x81;0x48;0x0f;0xba;0xee;0x20;
   0xeb;0x41;0x48;0x89;0xf2;0x48;0xff;0xce;0x48;0xc1;0xe6;0x04;
   0x45;0x8b;0x2c;0x31;0x41;0x81;0xe5;0xff;0xff;0xff;0x7f;0x48;
   0x89;0xc6;0x31;0xc9;0x41;0xb8;0x00;0x04;0x00;0x00;0xe8;0x66;
   0x00;0x00;0x00;0x48;0x85;0xc0;0x74;0x5b;0x4c;0x8b;0x4f;0x20;
   0x41;0x8b;0x14;0x81;0x4c;0x89;0xee;0xb9;0x03;0x00;0x00;0x00;
   0x48;0xc1;0xe1;0x1f;0x48;0x01;0xce;0x48;0xc1;0xe6;0x1f;0x48;
   0x01;0xc6;0xeb;0x12;0x48;0x8d;0x4b;0x01;0x48;0x89;0xce;0x48;
   0xc1;0xe6;0x1f;0xba;0x01;0x00;0x00;0x00;0xd3;0xe2;0xe8;0x86;
   0x01;0x00;0x00;0x48;0x85;0xc0;0x74;0x1f;0x48;0xff;0xc3;0x48;
   0x8b;0x4f;0x28;0x89;0x04;0x99;0x48;0x89;0x5f;0x30;0xe9;0x0d;
   0xff;0xff;0xff;0x31;0xc0;0xeb;0x08;0x48;0x8b;0x4f;0x28;0x42;
   0x8b;0x04;0xa1;0x41;0x5d;0x41;0x5c;0x5b;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_close_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_lintern_mc))));;

let HT_PROJECT_EXEC = X86_MK_EXEC_RULE ht_project_mc;;

let ht_project_saved = new_definition
 `ht_project_saved stack ra rbx0 h i s <=>
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = rbx0 /\
    read (memory :> bytes64 (word_sub stack (word 16))) s = h /\
    read (memory :> bytes64 (word_sub stack (word 24))) s = i`;;

let ht_project_enter_spec =
 `!pc stack ra rbx0 h i p target used.
    nonoverlapping (word_sub stack (word 24),24) (word pc,LENGTH ht_project_mc) /\
    nonoverlapping (word_sub stack (word 24),24) (word_add p (word 48),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = rbx0 /\ read R12 s = h /\ read R13 s = i /\
          read RDI s = p /\ read RSI s = target /\
          read (memory :> bytes64 (word_add p (word 48))) s = used)
     (\s. read RIP s = word(pc+12) /\ read RSP s = word_sub stack (word 24) /\
          ht_project_saved stack ra rbx0 h i s /\ read RBX s = used /\ read R12 s = target)
     (MAYCHANGE [RIP;RSP;RBX;R12] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_sub stack (word 24),24)])`;;


let HT_PROJECT_ENTER = prove
 (ht_project_enter_spec,
  REWRITE_TAC[fst HT_PROJECT_EXEC;ht_project_saved] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_PROJECT_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--5)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 24);;

let HT_PROJECT_NEXT = prove
 (`!pc used target. ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+12) /\
          read RBX s = used /\ read R12 s = target)
     (\s. read RIP s = if val target <= val used then word(pc+259) else word(pc+21))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_PROJECT_ANSWER = prove
 (`!pc p cache target id. ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+259) /\
          read RDI s = p /\ read R12 s = target /\
          read (memory :> bytes64 (word_add p (word 40))) s = cache /\
          read (memory :> bytes32 (word_add cache (word(4 * val target)))) s = id)
     (\s. read RIP s = word(pc+267) /\ read RAX s = word_zx id)
     (MAYCHANGE [RIP;RCX;RAX] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_PROJECT_RETURN = prove
 (`!pc stack ra rbx0 h i. ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+267) /\
          read RSP s = word_sub stack (word 24) /\ ht_project_saved stack ra rbx0 h i s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RBX s = rbx0 /\ read R12 s = h /\ read R13 s = i)
     (MAYCHANGE [RIP;RSP;RBX;R12;R13] ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_project_saved] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_PROJECT_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--4)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;


let ht_project_decode_spec =
 `!pc p base used key tag.
    word_ushr key 62 = word tag /\ tag < 4
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+21) /\
          read RDI s = p /\ read RBX s = word used /\
          read (memory :> bytes64 (word_add p (word 56))) s = base /\
          read (memory :> bytes64 (word_add base (word(16*used)))) s = key)
     (\s. read RSI s = key /\ read R9 s = base /\ read R10 s = word tag /\
          (if tag = 0 then read RIP s = word(pc+208)
           else read RDX s = word 0 /\
                read RIP s = (if tag = 1 then word(pc+226) else word(pc+64))))
     (MAYCHANGE [RIP;RAX;RDX;RSI;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;


let HT_PROJECT_DECODE = prove
 (ht_project_decode_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word tag:int64) = tag` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [1;2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_shl (word n) 4:int64 = word(16*n)`]) THEN
  ASSUME_TAC(WORD_RULE
    `word(1 * val(word(16*used):int64)):int64 = word(16*used)`) THEN
  X86_STEPS_TAC HT_PROJECT_EXEC (4--8) THEN
  ASM_CASES_TAC `tag = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_PROJECT_EXEC (9--11) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN CONV_TAC WORD_REDUCE_CONV);;

let ht_project_var_spec =
 `!pc used. ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+208) /\
          read RBX s = word used)
     (\s. read RIP s = word(pc+226) /\ read RSI s = ht_pack 0 (SUC used) 0 /\
          read RDX s = word_zx (word_shl (word 1:int32) (SUC used MOD 32)))
     (MAYCHANGE [RIP;RCX;RDX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;


let HT_PROJECT_VAR = prove
 (ht_project_var_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PROJECT_EXEC (1--5) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_pack] THEN CONV_TAC WORD_RULE;
    REWRITE_TAC[WORD_RULE `word_add (word i) (word 1):int64 = word(SUC i)`;
      VAL_WORD;DIMINDEX_64;DIMINDEX_8;GSYM (ARITH_RULE `2 EXP 8 = 256`);
      GSYM (ARITH_RULE `2 EXP 5 = 32`);MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV]);;

let ht_project_edges_spec =
 `!pc p cache used tag a b r.
    (tag = 2 \/ tag = 3) /\ used < 2 EXP 31 /\ a < 2 EXP 31 /\ b < 2 EXP 31
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+64) /\
          read RBX s = word used /\ read RDI s = p /\ read RSI s = ht_pack tag a b /\
          read R10 s = word tag /\
          read (memory :> bytes64 (word_add p (word 40))) s = cache /\
          (b <= used ==> read (memory :> bytes32 (word_add cache (word(4*b)))) s = r))
     (\s. if a <= used /\ b <= used
          then read RIP s = (if tag = 2 then word(pc+111) else word(pc+134)) /\
               read RSI s = word a /\ read RAX s = word_zx r /\ read R8 s = cache
          else read RIP s = word(pc+267) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RAX;RSI;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;


let HT_PROJECT_U32 = prove
 (`!x. x < 2 EXP 31 ==>
       val(word_zx (word x:int64):int32) = x /\
       val(word x:int64) = x /\ val(word x:int32) = x /\
       word_zx (word x:int32):int64 = word x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_ZX_GEN;VAL_WORD;
                                    DIMINDEX_64;DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a < 2 EXP 31 ==> a < 2 EXP 32 /\ a < 2 EXP 64`]);;


let HT_PROJECT_EDGES = prove
 (ht_project_edges_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tag < 4` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`tag:num`;`a:num`;`b:num`] HT_UNPACK) THEN
  ASM_REWRITE_TAC[ht_hi31;ht_lo31] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_PROJECT_EXEC (1--3) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_GOAL_ZX]) THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [4;5] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_MERGE_CF;VAL_WORD_SUB_EQ_0;GSYM LE_LT;
    CONJUNCT1(MATCH_MP HT_PROJECT_U32 (ASSUME `used < 2 EXP 31`));
    CONJUNCT1(MATCH_MP HT_PROJECT_U32 (ASSUME `b < 2 EXP 31`))]) THEN
  ASM_CASES_TAC `b <= used` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC; X86_STEPS_TAC HT_PROJECT_EXEC [6;7] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASSUME_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP HT_PROJECT_U32 (ASSUME `b < 2 EXP 31`)))) THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [6;7;8] THEN
  SUBGOAL_THEN `word_zx (word_and (word_zx (word (tag * 2147483648 + a):int64):int32)
                          (word 2147483647)):int64 = word a`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 31 = 2147483648`)] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
     [SYM th] THEN FIRST_ASSUM ACCEPT_TAC);ALL_TAC] THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [9;10] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_MERGE_CF;VAL_WORD_SUB_EQ_0;GSYM LE_LT;
    CONJUNCT1(MATCH_MP HT_PROJECT_U32 (ASSUME `used < 2 EXP 31`));
    CONJUNCT1(MATCH_MP HT_PROJECT_U32 (ASSUME `a < 2 EXP 31`))]) THEN
  ASM_CASES_TAC `a <= used` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_PROJECT_EXEC [11;12] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN
    REMOVE_THEN "tag" (DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC WORD_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    X86_STEPS_TAC HT_PROJECT_EXEC [11;12] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
