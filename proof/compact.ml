(* Compact interner. This file is used only in the specialized
   tree where links count words and heads include a membership mask. *)
needs "../../proof/fast.ml";;

let ht_bind_mc = define_assert_from_elf "ht_bind_mc" "../bind.o"
 [0x48;0x69;0xc1;0x31;0xc0;0xc3;0x61;0x48;0xc1;0xe8;0x24;0x21;
  0xd0;0x4d;0x8d;0x04;0xc0;0x45;0x8b;0x48;0x04;0x41;0x0f;0xab;
  0xc9;0x41;0x8b;0x00;0x73;0x12;0x48;0x3b;0x4c;0xc7;0xf0;0x74;
  0x25;0x8b;0x44;0xc7;0xf8;0x85;0xc0;0x75;0xf1;0x41;0x8b;0x00;
  0x39;0xd6;0x73;0xcf;0x8d;0x14;0x36;0x48;0x89;0x0c;0xd7;0x48;
  0x89;0x44;0xd7;0x08;0x8d;0x42;0x02;0x45;0x89;0x48;0x04;0x41;
  0x89;0x00;0xd1;0xe8;0xc3];;

let HT_BIND_EXEC = X86_MK_EXEC_RULE ht_bind_mc;;

let ht_hash = new_definition
 `ht_hash cap (k:int64) =
     val(word_and (word_ushr (word_mul k (word 0x61c3c031)) 36) (word cap))`;;

let HT_HASH_BOUND = prove
 (`!cap k. ht_hash cap k < 2 EXP 28`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_hash] THEN
  MATCH_MP_TAC LET_TRANS THEN
  EXISTS_TAC `val(word_ushr (word_mul k (word 0x61c3c031)) 36:int64)` THEN
  REWRITE_TAC[VAL_WORD_AND_LE;VAL_WORD_USHR] THEN
  MP_TAC(ISPEC `word_mul k (word 0x61c3c031):int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC);;

let HT_COMPACT_BOUNDS = prove
 (`!hash ks d. LENGTH ks < 2 EXP 31 ==>
    ALL (\p. SUC(FST p) < 2 EXP 31) (ht_bucket hash ks d)`,
  REWRITE_TAC[GSYM ALL_MEM;FORALL_PAIR_THM;FST;HT_BUCKET] THEN
  MESON_TAC[HT_RECORD_BOUND;ARITH_RULE `i < n /\ n < 2 EXP 31 ==> SUC i < 2 EXP 31`]);;

let HT_COMPACT_HEAD = prove
 (`!xs. ALL (\p. SUC(FST p) < 2 EXP 31) xs ==>
      ht_head xs < 2 EXP 31`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_head;ALL] THEN ARITH_TAC);;

let HT_COMPACT_SUCCESSOR = prove
 (`!i. i < 2 EXP 31 ==>
     word_zx (word(2*i):int32):int64 = word(2*i) /\
     word_ushr (word(2*i):int32) 1 = word i /\
     val(word(2*i):int32) = 2*i /\ val(word(2*i):int64) = 2*i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ZX_WORD;word_ushr;VAL_WORD;DIMINDEX_32;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i < 2 EXP 31 ==> 2*i < 2 EXP 32`;
     ARITH_RULE `i < 2 EXP 31 ==> 2*i < 2 EXP 64`] THEN
  TRY AP_TERM_TAC THEN ARITH_TAC);;

let HT_COMPACT_ADDR = prove
 (`!i. SUC i < 2 EXP 31 ==>
    word (8 * val(word(2*SUC i):int64) + 18446744073709551600):int64 = word(16*i) /\
    word (8 * val(word(2*SUC i):int64) + 18446744073709551608):int64 = word(16*i+8)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP HT_COMPACT_SUCCESSOR th]) THEN
  REWRITE_TAC[ARITH_RULE `8*(2*SUC i) + 18446744073709551600 = 16*i + 18446744073709551616`;
              ARITH_RULE `8*(2*SUC i) + 18446744073709551608 = (16*i+8) + 18446744073709551616`;
              prove (`word(x+18446744073709551616):int64 = word x`,
                REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0])]);;

let HT_COMPACT_LOW = prove
 (`!s p n. n < 2 EXP 31 /\ read (memory :> bytes64 p) s = word(2*n) ==>
         read (memory :> bytes32 p) s = word(2*n)`,
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);
              prove (`!x:int64. word_subword x (0,32):int32 = word_zx x`,BITBLAST_TAC);
              WORD_ZX_WORD;DIMINDEX_64] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 64`]);;

let ht_compact_walk_spec =
 `!xs base k pc. ALL (\p. SUC(FST p) < 2 EXP 31) xs ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word(pc + (if ht_head xs = 0 then 45 else 30)) /\
           read RDI s = base /\ read RAX s = word(2*ht_head xs) /\
           read RCX s = k /\ ht_chain base xs s)
      (\s. read RIP s = word(pc + (if ht_find xs k = 0 then 45 else 74)) /\
           read RAX s = word(2*ht_find xs k))
      (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_COMPACT_WALK = prove
 (ht_compact_walk_spec,
  REWRITE_TAC[SOME_FLAGS;fst HT_BIND_EXEC] THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_head;ht_find;ALL;ht_chain;ht_links;MEM] THEN
    REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`v:int64`;`xs:(num#int64)list`] THEN
  DISCH_TAC THEN REWRITE_TAC[ht_head;ht_find;ALL;FST;SND;NOT_SUC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `v:int64 = k` THEN ASM_REWRITE_TAC[NOT_SUC] THENL
   [REWRITE_TAC[HT_CHAIN_CONS;ht_chain;ht_links;MEM] THEN ENSURES_INIT_TAC "s0" THEN X86_VSTEPS_TAC HT_BIND_EXEC [1] THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP HT_COMPACT_ADDR th])) THEN
    SUBGOAL_THEN `read ZF s1` ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0]; ALL_TAC] THEN
    DISCARD_OLDSTATE_TAC "s1" THEN X86_STEPS_TAC HT_BIND_EXEC [2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_SEQUENCE_TAC `pc + (if ht_head xs = 0 then 45 else 30)`
     `\s. read RDI s = base /\ read RAX s = word(2*ht_head xs) /\
          read RCX s = k /\ ht_chain base xs s` THEN CONJ_TAC THENL
     [REWRITE_TAC[HT_CHAIN_CONS;ht_chain;ht_links;MEM] THEN ENSURES_INIT_TAC "s0" THEN X86_VSTEPS_TAC HT_BIND_EXEC [1] THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP HT_COMPACT_ADDR th])) THEN
    SUBGOAL_THEN `~(read ZF s1)` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    DISCARD_OLDSTATE_TAC "s1" THEN X86_STEPS_TAC HT_BIND_EXEC [2] THEN X86_VSTEPS_TAC HT_BIND_EXEC [3] THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_COMPACT_HEAD) THEN
    SUBGOAL_THEN `read RAX s3 = word(2*ht_head xs)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_REWRITE_TAC[MATCH_MP HT_COMPACT_ADDR th]) THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add base (word(16*i+8)))) s2 = word(2*ht_head xs)` SUBST1_TAC THENL
       [MATCH_MP_TAC HT_COMPACT_LOW THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[HT_COMPACT_SUCCESSOR]];ALL_TAC] THEN
    DISCARD_OLDSTATE_TAC "s3" THEN X86_STEPS_TAC HT_BIND_EXEC [4] THEN
    SUBGOAL_THEN `(read ZF s4 <=> ht_head xs = 0)`
      (fun th -> UNDISCH_THEN `read ZF s4 <=> val(word_zx(word (2*ht_head xs):int64):int32) = 0`
        (K ALL_TAC) THEN ASSUME_TAC th) THENL
     [ASM_SIMP_TAC[WORD_ZX_WORD;DIMINDEX_64;MOD_LT;HT_COMPACT_SUCCESSOR;
        ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 64`] THEN ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `ht_head xs = 0` THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_BIND_EXEC [5] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let ht_compact_probe_spec =
 `!xs base k pc p. ALL (\q. SUC(FST q) < 2 EXP 31) xs ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word(pc + 17) /\
           read RDI s = base /\ read R8 s = p /\ read RCX s = k /\
           read (memory :> bytes64 p) s = ht_filtered_word xs /\ ht_chain base xs s)
      (\s. read RIP s = word(pc + (if ht_find xs k = 0 then 48 else 74)) /\
           read RAX s = word(2*(if ht_find xs k = 0 then ht_head xs else ht_find xs k)) /\
           read R9 s = word_zx (ht_chain_mask (CONS (0,k) xs)))
      (MAYCHANGE [RIP;RAX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_COMPACT_PROBE = prove
 (ht_compact_probe_spec,
  REWRITE_TAC[SOME_FLAGS;fst HT_BIND_EXEC;HT_FILTER_HALVES;ht_chain_mask;SND] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_COMPACT_HEAD) THEN
  REWRITE_TAC[ht_chain] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BIND_EXEC [1;2;3] THEN
  FIRST_ASSUM (fun th -> RULE_ASSUM_TAC (SIMP_RULE[HT_CHAIN_BIT;MATCH_MP HT_COMPACT_SUCCESSOR th;WORD_ZX_ZX;
    DIMINDEX_32;DIMINDEX_64;ARITH_RULE `32 <= 64`])) THEN
  ASM_CASES_TAC `bit (ht_chain_bit k) (ht_chain_mask xs)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_CHAIN_PRESENT);
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_CHAIN_SKIP)] THEN
  X86_STEPS_TAC HT_BIND_EXEC [4] THENL
   [ALL_TAC; ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_bind_mc,HT_BIND_EXEC,0,ht_bind_mc,REWRITE_RULE[ht_chain] HT_COMPACT_WALK)
   [`xs:(num#int64)list`;`base:int64`;`k:int64`;`pc:num`] 5 THEN
  ASM_CASES_TAC `ht_find xs k = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_BIND_EXEC [6];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[HT_COMPACT_SUCCESSOR]);;

let HT_COMPACT_STORED = prove
 (`!hash ks base k pc p. LENGTH ks < 2 EXP 31 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word(pc + 17) /\
           read RDI s = base /\ read R8 s = p /\ read RCX s = k /\
           read (memory :> bytes64 p) s = ht_filtered_word (ht_bucket hash ks (hash k)) /\
           ht_storage hash ks base s)
      (\s. read RIP s = word(pc + (if ht_id hash ks k = 0 then 48 else 74)) /\
           read RAX s = word(2*(if ht_id hash ks k = 0 then ht_head (ht_bucket hash ks (hash k))
                                else ht_id hash ks k)) /\
           read R9 s = word_zx (ht_chain_mask (CONS (0,k) (ht_bucket hash ks (hash k)))))
      (MAYCHANGE [RIP;RAX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_id] THEN
  ENSURES_PRECONDITION_TAC
    `\s. bytes_loaded s (word pc) ht_bind_mc /\
         read RIP s = word(pc + 17) /\
         read RDI s = base /\ read R8 s = p /\ read RCX s = k /\
         read (memory :> bytes64 p) s = ht_filtered_word (ht_bucket hash ks (hash k)) /\
         ht_chain base (ht_bucket hash ks (hash k)) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_storage] THEN MESON_TAC[];
    MATCH_MP_TAC HT_COMPACT_PROBE THEN ASM_SIMP_TAC[HT_COMPACT_BOUNDS]]);;

(* The first three bytes of the multiplier also encode the failure
   return. The call site below checks this slice at offset 3. *)
let ht_compact_fail_mc = new_definition
 `ht_compact_fail_mc:byte list = [word 49;word 192;word 195]`;;

let HT_COMPACT_FAIL_EXEC = X86_MK_EXEC_RULE ht_compact_fail_mc;;

let HT_COMPACT_FAIL = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_compact_fail_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_COMPACT_FAIL_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_COMPACT_HASH = prove
 (`!w:int64 c:int64. word_zx
    (word_and (word_zx (word_ushr w 36)) (word_zx c):int32):int64 =
    word_and (word_ushr w 36) c`,
  BITBLAST_TAC);;

let HT_COMPACT_RET = prove
 (`!n. n < 2 EXP 31 ==>
    word_zx (word_ushr (word_zx (word(2*n):int64):int32) 1):int64 = word n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WORD_ZX_WORD;DIMINDEX_64;DIMINDEX_32;MOD_LT;
    ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 64`;
    HT_COMPACT_SUCCESSOR;ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 32`]);;

let HT_COMPACT_CMP = prove
 (`!n c. n < 2 EXP 31 /\ c < 2 EXP 31 ==>
     ((&(val(word_zx(word n:int64):int32)):int) - &(val(word_zx(word c:int64):int32)) =
      &(val(word_sub (word_zx(word n:int64)) (word_zx(word c:int64)):int32)) <=> ~(n < c))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VAL_WORD_SUB_CASES;VAL_WORD_ZX_GEN;DIMINDEX_32;
    VAL_WORD;MOD_LT;DIMINDEX_64;ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 64`;
    ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 32`] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[INT_OF_NUM_SUB] THENL
   [ASM_ARITH_TAC; SUBGOAL_THEN `n < c` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `(&n:int) < &c` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT];INT_ARITH_TAC]]);;

let HT_COMPACT_SCALE = prove
 (`!n. n < 2 EXP 31 ==>
    word_zx (word_sx (word_add (word n) (word(1*val(word n:int64))):int64):int32):int64 =
    word (2*n) /\
    8*val(word(2*n):int64) = 16*n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;
    ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 64`;
    ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 64`;ARITH_RULE `8*(2*n) = 16*n`;
    GSYM WORD_ADD;ARITH_RULE `n + 1*n = 2*n`;
    prove (`!x:int64. word_sx x:int32 = word_zx x`,BITBLAST_TAC);
    WORD_ZX_WORD;DIMINDEX_32;ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 32`]);;

let HT_COMPACT_INC = prove
 (`!n. SUC n < 2 EXP 31 ==>
    word_zx (word_sx (word_add (word(2*n)) (word 2):int64):int32):int64 =
    word (2*SUC n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM WORD_ADD;ARITH_RULE `2*n+2 = 2*SUC n`;
    prove (`!x:int64. word_sx x:int32 = word_zx x`,BITBLAST_TAC);
    WORD_ZX_WORD;DIMINDEX_32;DIMINDEX_64;MOD_LT;
    ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 64`;
    ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 32`]);;

(* Only the selected key must map to the physical bucket computed by
   this call. Other keys may occupy singleton buckets outside the table. *)
let ht_compact_general =
 `!hash ks k base cap tbl pc stack ra.
    ht_hash cap k = hash k /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bind_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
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

let HT_COMPACT_GENERAL = prove
 (ht_compact_general,
  REWRITE_TAC[ALLPAIRS;ALL;fst HT_BIND_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ks:int64 list) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `(hash:int64->num) k < 2 EXP 28` ASSUME_TAC THENL
   [MP_TAC(SPECL [`cap:num`;`k:int64`] HT_HASH_BOUND) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let split = MATCH_MP
   (REWRITE_RULE[RIGHT_IMP_FORALL_THM] (SPECL
    [`hash:int64->num`;`ks:int64 list`;`tbl:int64`;`2 EXP 28`;`(hash:int64->num) k`]
    HT_HEADS_SPLIT)) (ASSUME `(hash:int64->num) k < 2 EXP 28`) in
  REWRITE_TAC[HT_STORAGE;split] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BIND_EXEC [1;2;3;4] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_COMPACT_HASH;GSYM ht_hash;
    ASSUME `ht_hash cap k = (hash:int64->num) k`]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_bind_mc,HT_BIND_EXEC,0,ht_bind_mc,REWRITE_RULE[HT_STORAGE] HT_COMPACT_STORED)
   [`hash:int64->num`;`ks:int64 list`;`base:int64`;`k:int64`;`pc:num`;
    `word_add tbl (word(8*(hash:int64->num) k)):int64`] 5 THEN
  ASM_CASES_TAC `ht_id hash ks k = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;ht_intern_result;HT_STORAGE;split] THENL
   [ALL_TAC;
    SUBGOAL_THEN `ht_id hash ks k < 2 EXP 31` ASSUME_TAC THENL
     [MP_TAC(SPECL [`hash:int64->num`;`ks:int64 list`;`k:int64`] HT_ID_BOUND) THEN ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_BIND_EXEC [6;7] THEN ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[HT_COMPACT_RET]] THEN
  X86_STEPS_TAC HT_BIND_EXEC [6;7] THEN
  let cmp = MATCH_MP (SPECL [`LENGTH(ks:int64 list)`;`cap:num`] HT_COMPACT_CMP)
    (CONJ (ASSUME `LENGTH(ks:int64 list) < 2 EXP 31`) (ASSUME `cap < 2 EXP 31`)) in
  ASM_CASES_TAC `LENGTH(ks:int64 list) < cap` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[cmp;th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[ht_intern_result;HT_STORAGE_CONS] THEN REWRITE_TAC[HT_STORAGE;split] THENL
   [ALL_TAC;
    X86_SUBROUTINE_SIM_TAC
     (ht_bind_mc,HT_BIND_EXEC,3,ht_compact_fail_mc,HT_COMPACT_FAIL)
     [`pc + 3`;`stack:int64`;`ra:int64`] 8 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_BIND_EXEC [8] THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_COMPACT_SCALE th])) THEN
  X86_STEPS_TAC HT_BIND_EXEC [9;10;11] THEN
  SUBGOAL_THEN `SUC(LENGTH(ks:int64 list)) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_COMPACT_INC th])) THEN
  X86_STEPS_TAC HT_BIND_EXEC [12;13;14;15] THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_COMPACT_SCALE
    (ASSUME `LENGTH(ks:int64 list) < 2 EXP 31`)]) THEN
  ASM_SIMP_TAC[HT_COMPACT_RET;HT_BUCKET_CONS] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HT_FILTER_HALVES;ht_head;ht_chain_mask;FST;SND;WORD_ZX_WORD;
       DIMINDEX_64;DIMINDEX_32;MOD_LT;ARITH_RULE `n < 2 EXP 31 ==> 2*n < 2 EXP 64`;
       WORD_ZX_ZX;ARITH_RULE `32 <= 64`;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let HT_BIND_GENERAL = HT_COMPACT_GENERAL;;

let ht_compact_spec =
 `!ks k base cap tbl pc stack ra.
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bind_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl] s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result (ht_hash cap) ks base tbl (2 EXP 28) (ht_intern (ht_hash cap) cap ks k) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash cap k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`;;

let HT_BIND_SUBROUTINE = prove
 (ht_compact_spec,
  REPEAT GEN_TAC THEN MP_TAC (SPECL [`ht_hash cap`;`ks:int64 list`;`k:int64`;
    `base:int64`;`cap:num`;`tbl:int64`;`pc:num`;`stack:int64`;`ra:int64`] HT_COMPACT_GENERAL) THEN
  REWRITE_TAC[]);;
