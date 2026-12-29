(* The physical arena grows upwards, logical index zero is the last
   initialized cell. Reject an invalid distance before touching memory. *)
needs "x86/proofs/base.ml";;

let ht_get_mc = define_assert_from_elf "ht_get_mc" "../get.o"
 [0x48;0x29;0xd6;0x76;0x0b;0x48;0x8b;0x44;0xf7;0xf8;0xba;
  0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;0x31;0xd2;0xc3];;
let HT_GET_EXEC = X86_MK_EXEC_RULE ht_get_mc;;

let ht_put_mc = define_assert_from_elf "ht_put_mc" "../put.o"
 [0x31;0xc0;0x48;0x39;0xd6;0x73;0x08;0x48;0x89;0x0c;0xf7;
  0x48;0x8d;0x46;0x01;0xc3];;
let HT_PUT_EXEC = X86_MK_EXEC_RULE ht_put_mc;;

let ht_arena = new_definition
 `ht_arena base xs s <=>
     !i. i < LENGTH xs ==>
         read (memory :> bytes64
           (word_add base (word(8 * (LENGTH xs - 1 - i))))) s = EL i xs`;;

let HT_ARENA_CONS = prove
 (`!base x xs s. ht_arena base (CONS x xs) s <=>
    read (memory :> bytes64 (word_add base (word(8 * LENGTH xs)))) s = x /\
    ht_arena base xs s`,
  REWRITE_TAC[ht_arena;LENGTH] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [prove (`(!i. P i) <=> P 0 /\ (!i. P(SUC i))`, MESON_TAC[num_CASES])] THEN
  REWRITE_TAC[EL;HD;TL;LT_0;LT_SUC;ARITH_RULE `SUC n - 1 - SUC i = n - 1 - i`;
              ARITH_RULE `SUC n - 1 - 0 = n`]);;


let HT_GET_SUBROUTINE = prove
 (`!base xs i pc sp ra.
     LENGTH xs < 2 EXP 64 /\ i < 2 EXP 64
     ==> ensures x86
       (\s. bytes_loaded s (word pc) ht_get_mc /\
            read RIP s = word pc /\ read RSP s = sp /\
            read (memory :> bytes64 sp) s = ra /\
            C_ARGUMENTS [base;word(LENGTH xs);word i] s /\ ht_arena base xs s)
       (\s. read RIP s = ra /\ read RSP s = word_add sp (word 8) /\
            read RAX s = (if i < LENGTH xs then EL i xs else word 0) /\
            read RDX s = (if i < LENGTH xs then word 1 else word 0))
       (MAYCHANGE [RIP;RSP;RAX;RDX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;ht_arena;SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_GET_EXEC [1;2] THEN
  SUBGOAL_THEN
   `(val (word (LENGTH (xs:int64 list)):int64) < val (word i:int64) \/
     val (word_sub (word (LENGTH xs)) (word i):int64) = 0) <=> ~(i < LENGTH xs)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;MOD_LT;DIMINDEX_64] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `i < LENGTH (xs:int64 list)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_VSTEPS_TAC HT_GET_EXEC [3] THENL
   [SUBGOAL_THEN `read RAX s3 = EL i (xs:int64 list)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `word(8 * val(word_sub (word (LENGTH (xs:int64 list))) (word i):int64) +
             18446744073709551608):int64 = word(8 * (LENGTH xs - 1 - i))`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[VAL_WORD_SUB_CASES;VAL_WORD;MOD_LT;DIMINDEX_64;
                     ARITH_RULE `i < x ==> i <= x`;
                     ARITH_RULE `i < x ==> 8 * (x-i) + 18446744073709551608 =
                                          8 * (x-1-i) + 18446744073709551616`;
                     prove (`word(x + 18446744073709551616):int64 = word x`, REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0])];
        ASM_SIMP_TAC[]]; ALL_TAC];ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s3" THEN X86_STEPS_TAC HT_GET_EXEC [4;5] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_PUT_SUCCESS = prove
 (`!base xs cap x pc stack ra.
     LENGTH xs < cap /\ cap <= 2 EXP 61 /\
     nonoverlapping (word pc,LENGTH ht_put_mc) (base,8 * cap) /\
     nonoverlapping (stack,8) (base,8 * cap)
     ==> ensures x86
       (\s. bytes_loaded s (word pc) ht_put_mc /\
            read RIP s = word pc /\ read RSP s = stack /\
            read (memory :> bytes64 stack) s = ra /\
            C_ARGUMENTS [base;word(LENGTH xs);word cap;x] s /\ ht_arena base xs s)
       (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            read RAX s = word(SUC(LENGTH xs)) /\ ht_arena base (CONS x xs) s)
       (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes64 (word_add base (word(8 * LENGTH xs)))])`,
  REWRITE_TAC[fst HT_PUT_EXEC;C_ARGUMENTS;SOME_FLAGS;HT_ARENA_CONS;ht_arena] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH (xs:int64 list)):int64) = LENGTH xs /\
                val(word cap:int64) = cap` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_PUT_EXEC [1;2;3] THEN
  SUBGOAL_THEN `val(word(LENGTH (xs:int64 list)):int64) < val(word cap:int64)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_PUT_EXEC [4;5;6] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD]);;

let HT_PUT_FULL = prove
 (`!base used cap x pc stack ra.
     cap <= used /\ used < 2 EXP 64
     ==> ensures x86
       (\s. bytes_loaded s (word pc) ht_put_mc /\
            read RIP s = word pc /\ read RSP s = stack /\
            read (memory :> bytes64 stack) s = ra /\
            C_ARGUMENTS [base;word used;word cap;x] s)
       (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            read RAX s = word 0)
       (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst HT_PUT_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PUT_EXEC [1;2;3] THEN
  SUBGOAL_THEN `val(word cap:int64) <= val(word used:int64)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_64;NOT_LT;
      ARITH_RULE `cap <= used ==> used < 2 EXP 64 ==> cap < 2 EXP 64`];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_PUT_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[]);;

