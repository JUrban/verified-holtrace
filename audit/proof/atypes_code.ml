(* Save the parameter spine, compute the stamp and recover the type
   of the representation from the original wire slot. *)
needs "../../proof/atypes_read.ml";;
needs "../../proof/tystamp.ml";;

let ht_atypes_mc = define_assert_from_elf "ht_atypes_mc" "../atypes.o"
 ([0x48;0x8b;0x93;0xd0;0x01;0x00;0x00;0x48;0xc1;0xe2;0x05;0x48;
   0x03;0x93;0xc8;0x01;0x00;0x00;0x4c;0x8b;0x7a;0xf8;0x41;0x53;
   0x49;0x89;0xc3;0x4c;0x89;0xf8;0xe8;0xdb;0x00;0x00;0x00;0x41;
   0x5b;0x48;0x85;0xc0;0x75;0x01;0xc3;0x48;0x8b;0x53;0x60;0x4e;
   0x8b;0x3c;0xf2;0x4c;0x8b;0xb3;0xd8;0x01;0x00;0x00]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_ascheme_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tystamp_mc))));;

let HT_ATYPES_EXEC = X86_MK_EXEC_RULE ht_atypes_mc;;
let HT_AT_SC_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_atypes_mc ht_ascheme_mc 58;;
let HT_AT_TS_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_atypes_mc ht_tystamp_mc 254;;

let ht_at_push = new_definition
 `ht_at_push stack =
    MAYCHANGE [RIP;RSP;RAX;RDX;R11;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));memory :> bytes64 (word_sub stack (word 16))]`;;

let ht_at_pop = new_definition
 `ht_at_pop = MAYCHANGE [RIP;RSP;RDX;R11;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_at_stack = new_definition
 `ht_at_stack stack = word_sub stack (word 16):int64`;;

let HT_AT_OPEN = prove
 (`!pc stack ctx ptr n i k args.
    ALL (nonoverlapping (word pc,406))
      [(word_sub stack (word 8),8);(word_sub stack (word 16),8)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_atypes_mc /\ read RIP s = word pc /\ read RSP s = stack /\
          read RBX s = ctx /\ read RAX s = word k /\ read R11 s = args /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 456))) s = ptr /\
          read (memory :> bytes64 (ht_at_last ptr n)) s = word i)
     (\s. read RIP s = word(pc+254) /\ read RSP s = ht_at_stack stack /\
          read (memory :> bytes64 (ht_at_stack stack)) s = word(pc+35) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = args /\
          read R11 s = word k /\ read R15 s = word i /\ read RAX s = word i)
     (ht_at_push stack)`,
  REWRITE_TAC[ALL;ht_at_push;ht_at_last;ht_at_stack;SOME_FLAGS;
    WORD_RULE `word_sub (word_add p x) y:int64 = word_add p (word_sub x y)`] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word_add (word_shl (word n) 5) ptr) (word 18446744073709551608):int64 =
    word_add ptr (word_sub (word(32*n)) (word 8))` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_SHL_WORD;ARITH_RULE `2 EXP 5 = 32`;
      GSYM (WORD_REDUCE_CONV `word_neg(word 8):int64`)] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ATYPES_EXEC (1--8) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub (word_sub stack (word 8)) (word 8):int64 = word_sub stack (word 16)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_AT_BAD = prove
 (`!pc stack ra args. ensures x86
     (\s. bytes_loaded s (word pc) ht_atypes_mc /\ read RIP s = word(pc+35) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = args /\
          read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_at_pop`,
  REWRITE_TAC[ht_at_pop;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ATYPES_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_add (word_sub p n) n:int64 = p`]) THEN X86_STEPS_TAC HT_ATYPES_EXEC (2--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_AT_READY = prove
 (`!pc stack ctx tb u args mark st rt. u < 2 EXP 64 /\ ~(st = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_atypes_mc /\ read RIP s = word(pc+35) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = args /\
          read RBX s = ctx /\ read R14 s = word u /\ read RAX s = st /\
          read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
          read (memory :> bytes64 (word_add tb (word(8*u)))) s = rt /\
          read (memory :> bytes64 (word_add ctx (word 472))) s = word mark)
     (\s. read RIP s = word(pc+58) /\ read RSP s = stack /\
          read RAX s = st /\ read R11 s = args /\ read R14 s = word mark /\ read R15 s = rt)
     ht_at_pop`,
  REWRITE_TAC[ht_at_pop;SOME_FLAGS;GSYM VAL_EQ_0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word u:int64) = u` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ATYPES_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_add (word_sub p n) n:int64 = p`]) THEN X86_STEPS_TAC HT_ATYPES_EXEC (2--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
