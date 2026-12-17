(* The fused lookup keeps the head live and the stack untouched. *)
needs "../../proof/intern.ml";;

let ht_fast_mc = define_assert_from_elf "ht_fast_mc" "../fast.o"
 [0x49;0x8b;0x00;0x49;0x89;0xc1;0x48;0x85;0xc0;0x74;0x12;0x4c;
  0x8d;0x54;0x00;0xfe;0x4a;0x3b;0x0c;0xd7;0x74;0x20;0x4a;0x8b;
  0x44;0xd7;0x08;0xeb;0xe9;0x48;0x39;0xd6;0x73;0x14;0x48;0x8d;
  0x14;0x36;0x48;0x89;0x0c;0xd7;0x4c;0x89;0x4c;0xd7;0x08;0x48;
  0x8d;0x46;0x01;0x49;0x89;0x00;0xc3];;

let HT_FAST_EXEC = X86_MK_EXEC_RULE ht_fast_mc;;

let HT_FAST_STEP_TAC =
  REWRITE_TAC[HT_CHAIN_CONS;ht_chain;ht_links;MEM] THEN
  ENSURES_INIT_TAC "s1" THEN
  X86_STEPS_TAC HT_FAST_EXEC [2] THEN
  SUBGOAL_THEN `~(val(word (SUC i):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `SUC i < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_64;NOT_SUC];ALL_TAC] THEN
  X86_STEPS_TAC HT_FAST_EXEC [3;4] THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP HT_PAIR_OFFSET th])) THEN
  X86_VSTEPS_TAC HT_FAST_EXEC [5] THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC (MATCH_MP HT_PAIR_OFFSET th)) THEN
  SUBGOAL_THEN `(read ZF s5 <=> (v:int64 = k))`
    (fun th -> DISCARD_OLDSTATE_TAC "s5" THEN
       FIRST_ASSUM (fun eq ->
         if concl eq = `v:int64 = k` || concl eq = `~(v:int64 = k)` then
           ASSUME_TAC(REWRITE_RULE[eq] th) else failwith "key")) THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ] THEN ASM_MESON_TAC[];ALL_TAC];;

let HT_FAST_PROBE = prove
 (`!xs base k pc. ALL (\p. FST p < 2 EXP 60) xs ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_fast_mc /\
           read RIP s = word(pc + 6) /\
           read RDI s = base /\ read RAX s = word(ht_head xs) /\ read RCX s = k /\ ht_chain base xs s)
      (\s. read RIP s = word(pc + (if ht_find xs k = 0 then 29 else 54)) /\ read RAX s = word(ht_find xs k))
      (MAYCHANGE [RIP;RAX;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS;C_ARGUMENTS;GSYM CONJ_ASSOC;fst HT_FAST_EXEC] THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_head;ht_find;ALL;ht_chain;ht_links;MEM] THEN
    REPEAT GEN_TAC THEN X86_SIM_TAC HT_FAST_EXEC (1--2);
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`v:int64`;`xs:(num#int64)list`] THEN
  DISCH_TAC THEN REWRITE_TAC[ht_head;ht_find;ALL] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `v:int64 = k` THEN ASM_REWRITE_TAC[NOT_SUC] THENL
   [HT_FAST_STEP_TAC THEN X86_STEPS_TAC HT_FAST_EXEC [6] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_SEQUENCE_TAC `pc + 6`
     `\s. read RDI s = base /\ read RAX s = word(ht_head xs) /\
          read RCX s = k /\ ht_chain base xs s` THEN
    CONJ_TAC THENL
     [HT_FAST_STEP_TAC THEN X86_STEPS_TAC HT_FAST_EXEC [6] THEN
      X86_STEPS_TAC HT_FAST_EXEC [7;8] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;


let HT_FAST_STORED = prove
 (`!hash ks base k pc. LENGTH ks <= 2 EXP 60 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_fast_mc /\
           read RIP s = word(pc + 6) /\
           read RDI s = base /\ read RAX s = word(ht_head (ht_bucket hash ks (hash k))) /\
           read RCX s = k /\ ht_storage hash ks base s)
      (\s. read RIP s = word(pc + (if ht_id hash ks k = 0 then 29 else 54)) /\
           read RAX s = word(ht_id hash ks k))
      (MAYCHANGE [RIP;RAX;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_id] THEN
  ENSURES_PRECONDITION_TAC
    `\s. bytes_loaded s (word pc) ht_fast_mc /\
         read RIP s = word(pc + 6) /\
         read RDI s = base /\ read RAX s = word(ht_head (ht_bucket hash ks (hash k))) /\
         read RCX s = k /\ ht_chain base (ht_bucket hash ks (hash k)) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_storage] THEN MESON_TAC[];
    MATCH_MP_TAC HT_FAST_PROBE THEN ASM_MESON_TAC[HT_BUCKET_BOUNDS]]);;


let HT_FAST_SUBROUTINE = prove
 (`!hash ks k base cap tbl bins pc stack ra.
    LENGTH ks <= cap /\ cap <= 2 EXP 60 /\ hash k < bins /\ bins <= 2 EXP 61 /\
    nonoverlapping (base,16*cap) (tbl,8*bins) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_fast_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*bins)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_fast_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;word_add tbl (word(8*hash k))] s /\
           ht_storage hash ks base s /\ ht_heads hash ks tbl bins s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ALLPAIRS;ALL;fst HT_FAST_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ks:int64 list) <= 2 EXP 60` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  let split = MATCH_MP
   (REWRITE_RULE[RIGHT_IMP_FORALL_THM] (SPECL
    [`hash:int64->num`;`ks:int64 list`;`tbl:int64`;`bins:num`;`(hash:int64->num) k`]
    HT_HEADS_SPLIT)) (ASSUME `(hash:int64->num) k < bins`) in
  REWRITE_TAC[HT_STORAGE;split] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_FAST_EXEC [1;2] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_fast_mc,HT_FAST_EXEC,0,ht_fast_mc,REWRITE_RULE[HT_STORAGE] HT_FAST_STORED)
   [`hash:int64->num`;`ks:int64 list`;`base:int64`;`k:int64`;`pc:num`] 3 THEN
  ASM_CASES_TAC `ht_id hash ks k = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;ht_intern_result;HT_STORAGE;split] THENL
   [ALL_TAC;
    X86_STEPS_TAC HT_FAST_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `val(word(LENGTH(ks:int64 list)):int64) = LENGTH ks /\
                val(word cap:int64) = cap /\ val(word(2*LENGTH ks):int64) = 2*LENGTH ks`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_FAST_EXEC [4;5] THEN

  ASM_CASES_TAC `LENGTH(ks:int64 list) < cap` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM NOT_LT;th]) THEN
                           ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[ht_intern_result;HT_STORAGE_CONS] THEN REWRITE_TAC[HT_STORAGE;split] THENL
   [ALL_TAC;
    X86_STEPS_TAC HT_FAST_EXEC [6] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_FAST_EXEC [6] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_add (word n) (word(1*n)):int64 = word(2*n)`]) THEN
  X86_STEPS_TAC HT_FAST_EXEC [7;8;9;10;11] THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `8*(2*n) = 16*n`]) THEN
  FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP
   (REWRITE_RULE[RIGHT_IMP_FORALL_THM] (SPECL
    [`hash:int64->num`;`CONS (k:int64) ks`;`tbl:int64`;`bins:num`;`(hash:int64->num) k`]
    HT_HEADS_SPLIT)) th]) THEN
  ASM_REWRITE_TAC[ADD1;GSYM WORD_ADD;HT_BUCKET_CONS;ht_head] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC);;

let HT_FAST_CONTRACT = prove
 (`!hash ks k base cap tbl bins pc stack ra.
    cap <= 2 EXP 60 /\ hash k < bins /\ bins <= 2 EXP 61 /\
    nonoverlapping (base,16*cap) (tbl,8*bins) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_fast_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*bins)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_fast_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;word_add tbl (word(8*hash k))] s /\
           ht_dictionary hash cap base tbl bins ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_contract hash cap base tbl bins ks k s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_INTERN_POST THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_FAST_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;
