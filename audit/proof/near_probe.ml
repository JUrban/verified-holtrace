needs "../../proof/near.ml";;

let ht_near_walk_spec =
 `!xs base k pc. ALL (\p. SUC(FST p) < 2 EXP 31) xs ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_near_mc /\
           read RIP s = word(pc + (if ht_head xs = 0 then 80 else 65)) /\
           read RDI s = base /\ read RAX s = word(2*ht_head xs) /\
           read RCX s = k /\ ht_chain base xs s)
      (\s. read RIP s = word(pc + (if ht_find xs k = 0 then 80 else 109)) /\
           read RAX s = word(2*ht_find xs k))
      (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_NEAR_WALK = prove
 (ht_near_walk_spec,
  REWRITE_TAC[SOME_FLAGS;fst HT_NEAR_EXEC] THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_head;ht_find;ALL;ht_chain;ht_links;MEM] THEN
    REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`v:int64`;`xs:(num#int64)list`] THEN
  DISCH_TAC THEN REWRITE_TAC[ht_head;ht_find;ALL;FST;SND;NOT_SUC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `v:int64 = k` THEN ASM_REWRITE_TAC[NOT_SUC] THENL
   [REWRITE_TAC[HT_CHAIN_CONS;ht_chain;ht_links;MEM] THEN ENSURES_INIT_TAC "s0" THEN X86_VSTEPS_TAC HT_NEAR_EXEC [1] THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP HT_COMPACT_ADDR th])) THEN
    SUBGOAL_THEN `read ZF s1` ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0]; ALL_TAC] THEN
    DISCARD_OLDSTATE_TAC "s1" THEN X86_STEPS_TAC HT_NEAR_EXEC [2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_SEQUENCE_TAC `pc + (if ht_head xs = 0 then 80 else 65)`
     `\s. read RDI s = base /\ read RAX s = word(2*ht_head xs) /\
          read RCX s = k /\ ht_chain base xs s` THEN CONJ_TAC THENL
     [REWRITE_TAC[HT_CHAIN_CONS;ht_chain;ht_links;MEM] THEN ENSURES_INIT_TAC "s0" THEN X86_VSTEPS_TAC HT_NEAR_EXEC [1] THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP HT_COMPACT_ADDR th])) THEN
    SUBGOAL_THEN `~(read ZF s1)` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    DISCARD_OLDSTATE_TAC "s1" THEN X86_STEPS_TAC HT_NEAR_EXEC [2] THEN X86_VSTEPS_TAC HT_NEAR_EXEC [3] THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_COMPACT_HEAD) THEN
    SUBGOAL_THEN `read RAX s3 = word(2*ht_head xs)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_REWRITE_TAC[MATCH_MP HT_COMPACT_ADDR th]) THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add base (word(16*i+8)))) s2 = word(2*ht_head xs)` SUBST1_TAC THENL
       [MATCH_MP_TAC HT_COMPACT_LOW THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[HT_COMPACT_SUCCESSOR]];ALL_TAC] THEN
    DISCARD_OLDSTATE_TAC "s3" THEN X86_STEPS_TAC HT_NEAR_EXEC [4] THEN
    SUBGOAL_THEN `(read ZF s4 <=> ht_head xs = 0)`
      (fun th -> UNDISCH_THEN `read ZF s4 <=> val(word_zx(word (2*ht_head xs):int64):int32) = 0`
        (K ALL_TAC) THEN ASSUME_TAC th) THENL
     [ASM_SIMP_TAC[WORD_ZX_WORD;DIMINDEX_64;MOD_LT;HT_COMPACT_SUCCESSOR;
        ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 64`] THEN ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `ht_head xs = 0` THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_NEAR_EXEC [5] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let ht_near_probe_spec =
 `!xs base k pc p. ALL (\q. SUC(FST q) < 2 EXP 31) xs ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_near_mc /\
           read RIP s = word(pc + 52) /\
           read RDI s = base /\ read R8 s = p /\ read RCX s = k /\
           read (memory :> bytes64 p) s = ht_filtered_word xs /\ ht_chain base xs s)
      (\s. read RIP s = word(pc + (if ht_find xs k = 0 then 83 else 109)) /\
           read RAX s = word(2*(if ht_find xs k = 0 then ht_head xs else ht_find xs k)) /\
           read R9 s = word_zx (ht_chain_mask (CONS (0,k) xs)))
      (MAYCHANGE [RIP;RAX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_NEAR_PROBE = prove
 (ht_near_probe_spec,
  REWRITE_TAC[SOME_FLAGS;fst HT_NEAR_EXEC;HT_FILTER_HALVES;ht_chain_mask;SND] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_COMPACT_HEAD) THEN
  REWRITE_TAC[ht_chain] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_NEAR_EXEC [1;2;3] THEN
  FIRST_ASSUM (fun th -> RULE_ASSUM_TAC (SIMP_RULE[HT_CHAIN_BIT;MATCH_MP HT_COMPACT_SUCCESSOR th;WORD_ZX_ZX;
    DIMINDEX_32;DIMINDEX_64;ARITH_RULE `32 <= 64`])) THEN
  ASM_CASES_TAC `bit (ht_chain_bit k) (ht_chain_mask xs)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_CHAIN_PRESENT);
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_CHAIN_SKIP)] THEN
  X86_STEPS_TAC HT_NEAR_EXEC [4] THENL
   [ALL_TAC; ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_near_mc,HT_NEAR_EXEC,0,ht_near_mc,REWRITE_RULE[ht_chain] HT_NEAR_WALK)
   [`xs:(num#int64)list`;`base:int64`;`k:int64`;`pc:num`] 5 THEN
  ASM_CASES_TAC `ht_find xs k = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_NEAR_EXEC [6];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[HT_COMPACT_SUCCESSOR]);;

let HT_NEAR_STORED = prove
 (`!hash ks base k pc p. LENGTH ks < 2 EXP 31 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_near_mc /\
           read RIP s = word(pc + 52) /\
           read RDI s = base /\ read R8 s = p /\ read RCX s = k /\
           read (memory :> bytes64 p) s = ht_filtered_word (ht_bucket hash ks (hash k)) /\
           ht_storage hash ks base s)
      (\s. read RIP s = word(pc + (if ht_id hash ks k = 0 then 83 else 109)) /\
           read RAX s = word(2*(if ht_id hash ks k = 0 then ht_head (ht_bucket hash ks (hash k))
                                else ht_id hash ks k)) /\
           read R9 s = word_zx (ht_chain_mask (CONS (0,k) (ht_bucket hash ks (hash k)))))
      (MAYCHANGE [RIP;RAX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_id] THEN
  ENSURES_PRECONDITION_TAC
    `\s. bytes_loaded s (word pc) ht_near_mc /\
         read RIP s = word(pc + 52) /\
         read RDI s = base /\ read R8 s = p /\ read RCX s = k /\
         read (memory :> bytes64 p) s = ht_filtered_word (ht_bucket hash ks (hash k)) /\
         ht_chain base (ht_bucket hash ks (hash k)) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_storage] THEN MESON_TAC[];
    MATCH_MP_TAC HT_NEAR_PROBE THEN ASM_SIMP_TAC[HT_COMPACT_BOUNDS]]);;

let ht_near_general =
 `!hash ks k base cap tbl pc stack ra.
    ht_near cap k = hash k /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_near_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_near_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl] s /\
           ht_storage hash ks base s /\ ht_heads hash ks tbl (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result hash ks base tbl (2 EXP 28) (ht_intern hash cap ks k) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`;;

let HT_NEAR_GENERAL = prove
 (ht_near_general,
  REWRITE_TAC[ALLPAIRS;ALL;fst HT_NEAR_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ks:int64 list) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `(hash:int64->num) k < 2 EXP 28` ASSUME_TAC THENL
   [MP_TAC(SPECL [`cap:num`;`k:int64`] HT_NEAR_BOUND) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let split = MATCH_MP
   (REWRITE_RULE[RIGHT_IMP_FORALL_THM] (SPECL
    [`hash:int64->num`;`ks:int64 list`;`tbl:int64`;`2 EXP 28`;`(hash:int64->num) k`]
    HT_HEADS_SPLIT)) (ASSUME `(hash:int64->num) k < 2 EXP 28`) in
  REWRITE_TAC[HT_STORAGE;split] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_NEAR_EXEC (1--13) THEN
  RULE_ASSUM_TAC (SIMP_RULE[WORD_ZX_ZX;WORD_ZX_TRIVIAL;WORD_SX_TRIVIAL;WORD_SX_ZX;
    MULT_CLAUSES;WORD_VAL;HT_NEAR_CMP;GSYM HT_NEAR_DECODE;VAL_WORD_ZX;WORD_ZX_WORD;
    DIMINDEX_32;DIMINDEX_64;ARITH_RULE `32 <= 64`]) THEN
  let ceq = MATCH_MP (ARITH_RULE `cap < 2 EXP 31 ==> cap < 2 EXP 64`)
                (ASSUME `cap < 2 EXP 31`) in
  RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP MOD_LT ceq;GSYM ht_near;
    ASSUME `ht_near cap k = (hash:int64->num) k`]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_near_mc,HT_NEAR_EXEC,0,ht_near_mc,REWRITE_RULE[HT_STORAGE] HT_NEAR_STORED)
   [`hash:int64->num`;`ks:int64 list`;`base:int64`;`k:int64`;`pc:num`;
    `word_add tbl (word(8*(hash:int64->num) k)):int64`] 14 THEN
  ASM_CASES_TAC `ht_id hash ks k = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;ht_intern_result;HT_STORAGE;split] THENL
   [ALL_TAC;
    SUBGOAL_THEN `ht_id hash ks k < 2 EXP 31` ASSUME_TAC THENL
     [MP_TAC(SPECL [`hash:int64->num`;`ks:int64 list`;`k:int64`] HT_ID_BOUND) THEN ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_NEAR_EXEC [15;16] THEN ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[HT_COMPACT_RET]] THEN
  X86_STEPS_TAC HT_NEAR_EXEC [15;16] THEN
  let cmp = MATCH_MP (SPECL [`LENGTH(ks:int64 list)`;`cap:num`] HT_COMPACT_CMP)
    (CONJ (ASSUME `LENGTH(ks:int64 list) < 2 EXP 31`) (ASSUME `cap < 2 EXP 31`)) in
  ASM_CASES_TAC `LENGTH(ks:int64 list) < cap` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[cmp;th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[ht_intern_result;HT_STORAGE_CONS] THEN REWRITE_TAC[HT_STORAGE;split] THENL
   [ALL_TAC;
    X86_SUBROUTINE_SIM_TAC
     (ht_near_mc,HT_NEAR_EXEC,112,ht_compact_fail_mc,HT_COMPACT_FAIL)
     [`pc + 112`;`stack:int64`;`ra:int64`] 17 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_NEAR_EXEC [17] THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_COMPACT_SCALE th])) THEN
  X86_STEPS_TAC HT_NEAR_EXEC [18;19;20] THEN
  SUBGOAL_THEN `SUC(LENGTH(ks:int64 list)) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_COMPACT_INC th])) THEN
  X86_STEPS_TAC HT_NEAR_EXEC [21;22;23;24] THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_COMPACT_SCALE
    (ASSUME `LENGTH(ks:int64 list) < 2 EXP 31`)]) THEN
  ASM_SIMP_TAC[HT_COMPACT_RET;HT_BUCKET_CONS] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HT_FILTER_HALVES;ht_head;ht_chain_mask;FST;SND;WORD_ZX_WORD;
       DIMINDEX_64;DIMINDEX_32;MOD_LT;ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 64`;
       WORD_ZX_ZX;ARITH_RULE `32 <= 64`;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

