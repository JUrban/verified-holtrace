(* Combine cached children, and prepare the verified closing call. *)
needs "../../proof/project.ml";;

let HT_PROJECT_APP_BIT = prove
 (`!i. i < 2 EXP 31 ==> word_or (word i) (word 4294967296):int64 = ht_close_top 2 i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_close_top] THEN
  SUBGOAL_THEN `word_zx (word_zx (word i:int64):int32):int64 = word i`
    (fun th -> REWRITE_TAC[WORD_ADD] THEN
       ONCE_REWRITE_TAC[SYM th] THEN CONV_TAC WORD_BLAST) THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_64;DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a < 2 EXP 31 ==> a < 2 EXP 32 /\ a < 2 EXP 64`]);;

let ht_project_app_spec =
 `!pc p cache masks a i j l r.
    a < 2 EXP 31 /\ i < 2 EXP 31 /\ j < 2 EXP 31
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+111) /\
          read RDI s = p /\ read RSI s = word a /\ read RAX s = word j /\ read R8 s = cache /\
          read (memory :> bytes64 (word_add p (word 32))) s = masks /\
          read (memory :> bytes32 (word_add cache (word(4*a)))) s = word i /\
          read (memory :> bytes32 (word_add masks (word(4*i)))) s = l /\
          read (memory :> bytes32 (word_add masks (word(4*j)))) s = r)
     (\s. read RIP s = word(pc+226) /\ read RSI s = ht_pack 2 i j /\
          read RDX s = word_zx (word_or l r))
     (MAYCHANGE [RIP;RSI;RDX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;


let HT_PROJECT_APP = prove
 (ht_project_app_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun q -> STRIP_ASSUME_TAC(MATCH_MP HT_PROJECT_U32
    (ASSUME(vsubst [q,`a:num`] `a < 2 EXP 31`))))
    [`a:num`;`i:num`;`j:num`] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PROJECT_EXEC (1--9) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[HT_MERGE_ZX] THEN
  ASM_SIMP_TAC[HT_PROJECT_APP_BIT;ht_close_top;ht_pack] THEN CONV_TAC WORD_RULE);;

let ht_project_lam_spec =
 `!pc stack base a i key.
    nonoverlapping (word_sub stack (word 8),8) (word pc,LENGTH ht_project_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+134) /\
          read RSP s = stack /\ read RSI s = a /\ read RAX s = i /\ read R9 s = base /\
          read (memory :> bytes64 (ht_key_addr base a)) s = key)
     (\s. read RIP s = word(pc+273) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+171) /\
          read R13 s = ht_lo31 key /\ read RDX s = a /\ read RSI s = i /\
          read RCX s = word 0 /\ read R8 s = word 1024)
     (MAYCHANGE [RIP;RSP;R13;RSI;RDX;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))])`;;

let ht_project_lam_end_spec =
 `!pc p masks a i mask.
    i < 2 EXP 31
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+171) /\
          read RDI s = p /\ read RAX s = word i /\ read R13 s = word a /\
          read (memory :> bytes64 (word_add p (word 32))) s = masks /\
          (~(i = 0) ==> read (memory :> bytes32 (word_add masks (word(4*i)))) s = mask))
     (\s. if i = 0 then read RIP s = word(pc+267)
          else read RIP s = word(pc+226) /\ read RSI s = ht_pack 3 a i /\
               read RDX s = word_zx mask)
     (MAYCHANGE [RIP;RSI;RDX;RCX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;


let HT_PROJECT_LAM = prove
 (ht_project_lam_spec,
  REWRITE_TAC[SOME_FLAGS;fst HT_PROJECT_EXEC;ht_key_addr;ht_lo31] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `read (memory :> bytes32 (ht_key_addr base a)) s0 = word_zx(key:int64)`
    (ASSUME_TAC o REWRITE_RULE[ht_key_addr]) THENL
   [REWRITE_TAC[ht_key_addr] THEN
    UNDISCH_TAC `read (memory :> bytes64
     (word_add base (word(1 * val (word_shl (word_sub (a:int64) (word 1)) 4))))) s0 = key` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  X86_STEPS_TAC HT_PROJECT_EXEC (1--9) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[HT_GOAL_ZX]);;

let HT_PROJECT_LAM_END = prove
 (ht_project_lam_end_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_PROJECT_U32) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [1;2] THEN ASM_CASES_TAC `i = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_PROJECT_EXEC (3--11) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_pack] THEN CONV_TAC WORD_RULE);;

let HT_PROJECT_CALL = prove
 (`!pc stack. nonoverlapping (word_sub stack (word 8),8) (word pc,LENGTH ht_project_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+226) /\
          read RSP s = stack)
     (\s. read RIP s = word(pc+621) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+231))
     (MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))])`,
  REWRITE_TAC[fst HT_PROJECT_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_project_publish_spec =
 `!pc p cache used i.
    SUC used < 2 EXP 31 /\ i < 2 EXP 31 /\
    nonoverlapping (word_add cache (word(4*SUC used)),4) (word pc,LENGTH ht_project_mc) /\
    nonoverlapping (word_add cache (word(4*SUC used)),4) (word_add p (word 48),8) /\
    nonoverlapping (word_add p (word 48),8) (word pc,LENGTH ht_project_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_project_mc /\ read RIP s = word(pc+231) /\
          read RDI s = p /\ read RBX s = word used /\ read RAX s = word i /\
          read (memory :> bytes64 (word_add p (word 40))) s = cache)
     (\s. if i = 0 then read RIP s = word(pc+267)
          else read RIP s = word(pc+12) /\ read RBX s = word(SUC used) /\
               read (memory :> bytes32 (word_add cache (word(4*SUC used)))) s = word i /\
               read (memory :> bytes64 (word_add p (word 48))) s = word(SUC used))
     (MAYCHANGE [RIP;RBX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes32 (word_add cache (word(4*SUC used)))] ,,
      MAYCHANGE [memory :> bytes64 (word_add p (word 48))])`;;


let HT_PROJECT_PUBLISH = prove
 (ht_project_publish_spec,
  REWRITE_TAC[SOME_FLAGS;fst HT_PROJECT_EXEC] THEN REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_PROJECT_U32 (ASSUME `i < 2 EXP 31`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_PROJECT_U32 (ASSUME `SUC used < 2 EXP 31`)) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [1;2] THEN ASM_CASES_TAC `i = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [3;4] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word i) (word 1):int64 = word(SUC i)`]) THEN
  X86_STEPS_TAC HT_PROJECT_EXEC [5;6;7] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[]);;
