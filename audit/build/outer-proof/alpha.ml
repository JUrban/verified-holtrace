(* Compare two named IDs, using the cache for distinct IDs. *)
needs "../outer-proof/project_return.ml";;

let ht_alpha_mc = define_assert_from_elf "ht_alpha_mc" "../alpha.o"
 ([0x48;0x39;0xd6;0x74;0x20;0x48;0x89;0xd1;0x48;0x0f;0x42;0xce;
   0x48;0x0f;0x42;0xf2;0x51;0xe8;0x1b;0x00;0x00;0x00;0x59;0x48;
   0x85;0xc0;0x74;0x0e;0x48;0x8b;0x57;0x28;0x3b;0x04;0x8a;0x75;
   0x06;0xb8;0x01;0x00;0x00;0x00;0xc3;0xb8;0x02;0x00;0x00;0x00;
   0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_mproject_mc))));;

let HT_ALPHA_EXEC = X86_MK_EXEC_RULE ht_alpha_mc;;

let HT_ALPHA_SAME = prove
 (`!pc stack ra i. ensures x86
     (\s. bytes_loaded s (word pc) ht_alpha_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RSI s = i /\ read RDX s = i)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ALPHA_EXEC [1;2] THEN RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0]) THEN
  X86_STEPS_TAC HT_ALPHA_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_alpha_order_spec =
 `!pc stack i j.
    i < 2 EXP 31 /\ j < 2 EXP 31 /\ ~(i = j) /\
    nonoverlapping (word_sub stack (word 16),16) (word pc,LENGTH ht_alpha_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_alpha_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read RSI s = word i /\ read RDX s = word j)
     (\s. read RIP s = word(pc+49) /\ read RSP s = word_sub stack (word 16) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+22) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(MIN i j) /\
          read RSI s = word(MAX i j))
     (MAYCHANGE [RIP;RSP;RCX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_sub stack (word 16),16)])`;;


let HT_ALPHA_ORDER = prove
 (ht_alpha_order_spec,
  REWRITE_TAC[fst HT_ALPHA_EXEC;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_PROJECT_U32 (ASSUME `i < 2 EXP 31`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_PROJECT_U32 (ASSUME `j < 2 EXP 31`)) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ALPHA_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;
    MATCH_MP HT_PROJECT_U32 (ASSUME `i < 2 EXP 31`);
    MATCH_MP HT_PROJECT_U32 (ASSUME `j < 2 EXP 31`);ASSUME `~(i = j:num)`]) THEN
  X86_STEPS_TAC HT_ALPHA_EXEC (3--7) THEN HT_PAIR_STACK_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[ARITH_RULE `i < j ==> MIN i j = i /\ MAX i j = j`;
     ARITH_RULE `~(i < j) ==> MIN i j = j /\ MAX i j = i`];
    ht_wrap_frame_tac 16]);;

let ht_alpha_tail_spec =
 `!pc stack ra p cache low small high.
    low < 2 EXP 31
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_alpha_mc /\ read RIP s = word(pc+22) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word low /\
          read RDI s = p /\ read RAX s = high /\
          (~(high = word 0) ==>
           read (memory :> bytes64 (word_add p (word 40))) s = cache /\
           read (memory :> bytes32 (word_add cache (word(4*low)))) s = small))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = (if high = word 0 then word 0
                        else if word_zx high = small then word 1 else word 2))
     (MAYCHANGE [RIP;RSP;RAX;RCX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;


let HT_ALPHA_TAIL = prove
 (ht_alpha_tail_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_PROJECT_U32 (ASSUME `low < 2 EXP 31`)) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ALPHA_EXEC [1;2;3] THEN HT_PAIR_STACK_TAC THEN
  ASM_CASES_TAC `high:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_ALPHA_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_STEPS_TAC HT_ALPHA_EXEC [4;5;6] THEN
  ASM_CASES_TAC `word_zx (high:int64):int32 = small` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;th]) THEN
    ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_ALPHA_EXEC [7;8] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
