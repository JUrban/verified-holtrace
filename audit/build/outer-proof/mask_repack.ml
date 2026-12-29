(* Reassemble an application or lambda and set the reserved mask bit. *)
needs "../outer-proof/mask_origin.ml";;
needs "../outer-proof/close_repack.ml";;

let ht_mclose_repack_spec =
 `!pc p masks tag a b l r.
    (tag = 2 \/ tag = 3) /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\ 0 < b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\
          read RIP s = word(pc+182) /\ read RDI s = p /\
          read RAX s = word b /\ read RBX s = ht_close_top tag a /\
          read (memory :> bytes64 (word_add p (word 32))) s = masks /\
          read (memory :> bytes32 (word_add masks (word(4*b)))) s = r /\
          (tag = 2 ==> read (memory :> bytes32 (word_add masks (word(4*a)))) s = l))
     (\s. read RIP s = word(pc+222) /\
          read RSI s = ht_pack tag a b /\
          read RDX s = word_zx (if tag = 2 then word_or r l else word_or r (word(2 EXP 15))))
     (MAYCHANGE [RIP;RSI;RDX;RCX;R8;RBX] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [events])`;;


let HT_MCLOSE_REPACK = prove
 (ht_mclose_repack_spec,
  REWRITE_TAC[fst HT_MCLOSE_EXEC;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `val(word b:int64) = b /\ ~(b=0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MCLOSE_EXEC (1--6) THEN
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
   [X86_STEPS_TAC HT_MCLOSE_EXEC [7] THEN
    SUBGOAL_THEN `val(word_zx (word_zx (ht_close_top 2 a):int32):int64) = a`
      ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_ZX_GEN;ht_close_top;VAL_WORD;DIMINDEX_64;DIMINDEX_32;
        MOD_MOD_EXP_MIN;ARITH_RULE `MIN 32 64 = 32`;ARITH_RULE `MIN 64 32 = 32`] THEN
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_MCLOSE_EXEC [8;9;10;11];
    X86_STEPS_TAC HT_MCLOSE_EXEC [7;8;9]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `~(3=2)`] THEN
  REWRITE_TAC[ht_close_top;ht_pack;ARITH_RULE `2 EXP 31 = 2147483648`; ARITH_RULE `2 EXP 15 = 32768`;WORD_BLAST
    `word_zx (word_zx (w:int32):int64):int32 = w`] THEN
  CONV_TAC WORD_RULE);;

let HT_MCLOSE_REUSE = prove
 (`!pc k saved r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\ read RIP s = word(pc+222) /\
          read RSI s = k /\ read R15 s = saved /\ read R12 s = r)
     (\s. if k = saved then read RIP s = word(pc+241) /\ read RAX s = word_ushr r 32
          else read RIP s = word(pc+236))
     (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MCLOSE_EXEC [1;2] THEN ASM_CASES_TAC `k:int64 = saved` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;th]) THEN
    ASSUME_TAC th) THENL [X86_STEPS_TAC HT_MCLOSE_EXEC [3;4;5];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MCLOSE_CALL = prove
 (`!pc stack. nonoverlapping (word_sub stack (word 8),8) (word pc,LENGTH ht_mclose_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\ read RIP s = word(pc+236) /\
          read RSP s = stack)
     (\s. read RIP s = word(pc+251) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+241))
     (MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))])`,
  REWRITE_TAC[fst HT_MCLOSE_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MCLOSE_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
