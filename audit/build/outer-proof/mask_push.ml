(* Save the source key, projection ID and variable before descending. *)
needs "../outer-proof/mask_repack.ml";;

let ht_mclose_push_spec =
 `!pc stack tag a b v d n id rbx0 h i j k.
    (tag = 2 \/ tag = 3) /\ id < 2 EXP 31 /\ v < 2 EXP 31 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
    nonoverlapping (word_sub stack (word 48),48) (word pc,LENGTH ht_mclose_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\ read RIP s = word(pc+84) /\
          read RSP s = stack /\ ht_close_regs rbx0 h i j k s /\
          read RAX s = ht_pack tag a b /\ read R10 s = word tag /\
          read RSI s = word id /\ read RDX s = word v /\ read RCX s = word d /\ read R8 s = word(SUC n))
     (\s. read RIP s = word pc /\ read RSP s = word_sub stack (word 48) /\
          ht_close_saved stack rbx0 h i j k s /\
          read (memory :> bytes64 (word_sub stack (word 48))) s =
            word(pc + (if tag = 2 then 138 else 182)) /\
          read RSI s = word(if tag = 2 then a else b) /\ read RDX s = word v /\
          read RCX s = word(if tag = 2 then d else SUC d) /\ read R8 s = word n /\
          ht_close_regs (if tag = 2 then rbx0 else ht_close_top 3 a) (ht_mslot v id)
            (word(if tag = 2 then d else SUC d)) (word n) (ht_pack tag a b) s)
     (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RSI;R8;RBX;R12;R13;R14;R15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_sub stack (word 48),48)])`;;


let HT_MCLOSE_PUSH = prove
 (ht_mclose_push_spec,
  REWRITE_TAC[fst HT_MCLOSE_EXEC;SOME_FLAGS;ht_close_regs;ht_close_saved] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tag < 4` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`tag:num`;`a:num`;`b:num`] HT_UNPACK) THEN
  ASM_REWRITE_TAC[ht_hi31;ht_lo31] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP (SPECL [`v:num`;`id:num`] HT_MSLOT)
    (CONJ (ASSUME `v < 2 EXP 31`) (ASSUME `id < 2 EXP 31`))) THEN
  ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_MCLOSE_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--5)) THEN
  X86_STEPS_TAC HT_MCLOSE_EXEC (6--15) THEN
  REMOVE_THEN "tag" (DISJ_CASES_THEN (fun th ->
    RULE_ASSUM_TAC (REWRITE_RULE[th;HT_GOAL_ZX;VAL_WORD_SUB_EQ_0;VAL_EQ;
      WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`]) THEN
    RULE_ASSUM_TAC (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN SUBST1_TAC th)) THENL
   [X86_STEPS_TAC HT_MCLOSE_EXEC [16;17;18];
    X86_STEPS_TAC HT_MCLOSE_EXEC (16--23)] THEN
  HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM ht_mslot]) THEN
  ASM_REWRITE_TAC[HT_GOAL_ZX;ht_close_top;ARITH_RULE `~(3=2)`;
    WORD_RULE `word_add (word n) (word 1):int64 = word(SUC n)`] THEN
  (CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
     [SYM th] THEN FIRST_ASSUM ACCEPT_TAC) ORELSE CONV_TAC NUM_REDUCE_CONV;
    ht_wrap_frame_tac 48]));;

let ht_mclose_next_spec =
 `!pc stack a b v d n id old.
    v < 2 EXP 31 /\ id < 2 EXP 31 /\ old < 2 EXP 31 /\ b < 2 EXP 31 /\
    0 < a /\ a < 2 EXP 31 /\
    nonoverlapping (word_sub stack (word 48),8) (word pc,LENGTH ht_mclose_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\ read RIP s = word(pc+138) /\
          read RSP s = word_sub stack (word 40) /\ read RAX s = word a /\
          read R12 s = ht_mslot v id /\ read R13 s = d /\ read R14 s = n /\ read R15 s = ht_pack 2 old b)
     (\s. read RIP s = word pc /\ read RSP s = word_sub stack (word 48) /\
          read (memory :> bytes64 (word_sub stack (word 48))) s = word(pc+182) /\
          read RSI s = word b /\ read RDX s = word v /\ read RCX s = d /\ read R8 s = n /\
          read RBX s = ht_close_top 2 a)
     (MAYCHANGE [RIP;RSP;RDX;RCX;RSI;R8;RBX] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 48))])`;;


let HT_MCLOSE_NEXT = prove
 (ht_mclose_next_spec,
  REWRITE_TAC[fst HT_MCLOSE_EXEC;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word a:int64) = a /\ ~(a=0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MCLOSE_EXEC (1--11) THEN HT_PAIR_STACK_TAC THEN
  MP_TAC (SPECL [`2`;`old:num`;`b:num`] HT_UNPACK) THEN
  ASM_REWRITE_TAC[ht_lo31;ARITH_RULE `2 < 4`] THEN STRIP_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[ht_close_top;HT_GOAL_ZX;HT_MSLOT] THEN
  SUBGOAL_THEN `word_zx (word_zx (word a:int64):int32):int64 = word a`
    (fun th -> REWRITE_TAC[WORD_ADD] THEN
       ONCE_REWRITE_TAC[SYM th] THEN CONV_TAC WORD_BLAST) THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN;DIMINDEX_64;DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a < 2 EXP 31 ==> a < 2 EXP 32 /\ a < 2 EXP 64`]);;

let HT_MCLOSE_ZERO = prove
 (`!pc q. (q = 138 \/ q = 182) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\ read RIP s = word(pc+q) /\
          read RAX s = word 0)
     (\s. read RIP s = word(pc+241))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MCLOSE_EXEC [1;2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MCLOSE_POP = prove
 (`!pc stack ra rbx0 h i j k.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\ read RIP s = word(pc+241) /\
          read RSP s = word_sub stack (word 40) /\ ht_close_saved stack rbx0 h i j k s /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h i j k s)
     (MAYCHANGE [RIP;RSP;RBX;R12;R13;R14;R15] ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_close_saved;ht_close_regs] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_MCLOSE_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--6)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
