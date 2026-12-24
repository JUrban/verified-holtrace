(* Combine a closed operand with its pending application or lambda. *)
needs "../outer-proof/close_terms.ml";;
needs "../outer-proof/wrapb.ml";;

let ht_close_top = new_definition
 `ht_close_top tag a:int64 = word(tag * 2 EXP 31 + a)`;;

let ht_close_repack_spec =
 `!pc stack p masks tag a b l r.
    (tag = 2 \/ tag = 3) /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\ 0 < b /\
    nonoverlapping (word_sub stack (word 8),8) (word pc,LENGTH ht_close_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\
          read RIP s = word(pc+176) /\ read RSP s = stack /\ read RDI s = p /\
          read RAX s = word b /\ read RBX s = ht_close_top tag a /\
          read (memory :> bytes64 (word_add p (word 32))) s = masks /\
          read (memory :> bytes32 (word_add masks (word(4*b)))) s = r /\
          (tag = 2 ==> read (memory :> bytes32 (word_add masks (word(4*a)))) s = l))
     (\s. read RIP s = word(pc+225) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+215) /\
          read RSI s = ht_pack tag a b /\
          read RDX s = word_zx (if tag = 2 then word_or r l else r))
     (MAYCHANGE [RIP;RSP;RSI;RDX;RCX;R8;RBX] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))])`;;


let HT_CLOSE_REPACK = prove
 (ht_close_repack_spec,
  REWRITE_TAC[fst HT_CLOSE_EXEC;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `val(word b:int64) = b /\ ~(b=0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLOSE_EXEC (1--6) THEN
  SUBGOAL_THEN `bit 31 (ht_close_top tag a) <=> tag = 3`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[BIT_VAL;ht_close_top;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE
     `(t = 2 \/ t = 3) /\ x < 2 EXP 31 ==> t * 2 EXP 31 + x < 2 EXP 64`] THEN
    SUBGOAL_THEN `(tag * 2 EXP 31 + a) DIV 2 EXP 31 = tag` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `a:num` THEN ASM_ARITH_TAC;
      REMOVE_THEN "tag" (DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REMOVE_THEN "tag" (DISJ_CASES_THEN (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th;ARITH_RULE `~(2 = 3)`]) THEN SUBST1_TAC th)) THENL
   [X86_STEPS_TAC HT_CLOSE_EXEC [7] THEN
    SUBGOAL_THEN `val(word_zx (word_zx (ht_close_top 2 a):int32):int64) = a`
      ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_ZX_GEN;ht_close_top;VAL_WORD;DIMINDEX_64;DIMINDEX_32;
        MOD_MOD_EXP_MIN;ARITH_RULE `MIN 32 64 = 32`;ARITH_RULE `MIN 64 32 = 32`] THEN
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_CLOSE_EXEC [8;9;10;11];
    X86_STEPS_TAC HT_CLOSE_EXEC [7;8;9]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `~(3=2)`] THEN
  REWRITE_TAC[ht_close_top;ht_pack;WORD_BLAST
    `word_zx (word_zx (w:int32):int64):int32 = w`] THEN
  CONV_TAC WORD_RULE);;

let ht_close_regs = new_definition
 `ht_close_regs rbx0 h i j k s <=>
    read RBX s = rbx0 /\ read R12 s = h /\ read R13 s = i /\
    read R14 s = j /\ read R15 s = k`;;

let ht_close_saved = new_definition
 `ht_close_saved stack rbx0 h i j k s <=>
    read (memory :> bytes64 (word_sub stack (word 8))) s = rbx0 /\
    read (memory :> bytes64 (word_sub stack (word 16))) s = h /\
    read (memory :> bytes64 (word_sub stack (word 24))) s = i /\
    read (memory :> bytes64 (word_sub stack (word 32))) s = j /\
    read (memory :> bytes64 (word_sub stack (word 40))) s = k`;;

let ht_close_push_spec =
 `!pc stack tag a b v d n rbx0 h i j k.
    (tag = 2 \/ tag = 3) /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
    nonoverlapping (word_sub stack (word 48),48) (word pc,LENGTH ht_close_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word(pc+84) /\
          read RSP s = stack /\ ht_close_regs rbx0 h i j k s /\
          read RAX s = ht_pack tag a b /\ read R10 s = word tag /\
          read RDX s = v /\ read RCX s = word d /\ read R8 s = word(SUC n))
     (\s. read RIP s = word pc /\ read RSP s = word_sub stack (word 48) /\
          ht_close_saved stack rbx0 h i j k s /\
          read (memory :> bytes64 (word_sub stack (word 48))) s =
            word(pc + (if tag = 2 then 138 else 176)) /\
          read RSI s = word(if tag = 2 then a else b) /\ read RDX s = v /\
          read RCX s = word(if tag = 2 then d else SUC d) /\ read R8 s = word n /\
          ht_close_regs (if tag = 2 then rbx0 else ht_close_top 3 a) v
            (word(if tag = 2 then d else SUC d)) (word n) (word b) s)
     (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RSI;R8;RBX;R12;R13;R14;R15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_sub stack (word 48),48)])`;;


let HT_CLOSE_PUSH = prove
 (ht_close_push_spec,
  REWRITE_TAC[fst HT_CLOSE_EXEC;SOME_FLAGS;ht_close_regs;ht_close_saved] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tag < 4` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`tag:num`;`a:num`;`b:num`] HT_UNPACK) THEN
  ASM_REWRITE_TAC[ht_hi31;ht_lo31] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_CLOSE_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--5)) THEN
  X86_STEPS_TAC HT_CLOSE_EXEC (6--14) THEN
  REMOVE_THEN "tag" (DISJ_CASES_THEN (fun th ->
    RULE_ASSUM_TAC (REWRITE_RULE[th;HT_GOAL_ZX;VAL_WORD_SUB_EQ_0;VAL_EQ;
      WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`]) THEN
    RULE_ASSUM_TAC (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN SUBST1_TAC th)) THENL
   [X86_STEPS_TAC HT_CLOSE_EXEC [15;16;17];
    X86_STEPS_TAC HT_CLOSE_EXEC (15--21)] THEN
  HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[HT_GOAL_ZX;ht_close_top;ARITH_RULE `~(3=2)`;
    WORD_RULE `word_add (word n) (word 1):int64 = word(SUC n)`] THEN
  (CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
     [SYM th] THEN FIRST_ASSUM ACCEPT_TAC) ORELSE CONV_TAC NUM_REDUCE_CONV;
    ht_wrap_frame_tac 48]));;

let ht_close_next_spec =
 `!pc stack a b v d n.
    0 < a /\ a < 2 EXP 31 /\
    nonoverlapping (word_sub stack (word 48),8) (word pc,LENGTH ht_close_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word(pc+138) /\
          read RSP s = word_sub stack (word 40) /\ read RAX s = word a /\
          read R12 s = v /\ read R13 s = d /\ read R14 s = n /\ read R15 s = b)
     (\s. read RIP s = word pc /\ read RSP s = word_sub stack (word 48) /\
          read (memory :> bytes64 (word_sub stack (word 48))) s = word(pc+176) /\
          read RSI s = b /\ read RDX s = v /\ read RCX s = d /\ read R8 s = n /\
          read RBX s = ht_close_top 2 a)
     (MAYCHANGE [RIP;RSP;RDX;RCX;RSI;R8;RBX] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 48))])`;;


let HT_CLOSE_NEXT = prove
 (ht_close_next_spec,
  REWRITE_TAC[fst HT_CLOSE_EXEC;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word a:int64) = a /\ ~(a=0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLOSE_EXEC (1--10) THEN HT_PAIR_STACK_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_close_top] THEN
  SUBGOAL_THEN `word_zx (word_zx (word a:int64):int32):int64 = word a`
    (fun th -> REWRITE_TAC[WORD_ADD] THEN
       ONCE_REWRITE_TAC[SYM th] THEN CONV_TAC WORD_BLAST) THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN;DIMINDEX_64;DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a < 2 EXP 31 ==> a < 2 EXP 32 /\ a < 2 EXP 64`]);;

let HT_CLOSE_ZERO = prove
 (`!pc q. (q = 138 \/ q = 176) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word(pc+q) /\
          read RAX s = word 0)
     (\s. read RIP s = word(pc+215))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_CLOSE_EXEC [1;2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CLOSE_POP = prove
 (`!pc stack ra rbx0 h i j k.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word(pc+215) /\
          read RSP s = word_sub stack (word 40) /\ ht_close_saved stack rbx0 h i j k s /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h i j k s)
     (MAYCHANGE [RIP;RSP;RBX;R12;R13;R14;R15] ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_close_saved;ht_close_regs] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_CLOSE_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--6)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
