(* The complete payload of an application declaration, after stripping
   the opcode and line feed. *)
needs "../../proof/args.ml";;
needs "../../proof/apply.ml";;

needs "../../proof/fast_args.ml";;

let ht_combine_mc = define_assert_from_elf "ht_combine_mc" "../comb.o"
 ([0x48;0x8b;0x44;0x24;0x08;0x50;0xe8;0x12;0x01;0x00;0x00;0x48;
   0x83;0xc4;0x08;0x48;0x83;0xfa;0xff;0x74;0x33;0x48;0x89;0xc6;
   0x49;0x89;0xd3;0x48;0x89;0xca;0x4c;0x89;0xd9;0x48;0x8b;0x7c;
   0x24;0x10;0x4c;0x8b;0x44;0x24;0x18;0x4c;0x8b;0x4c;0x24;0x20;
   0x51;0x48;0x8b;0x44;0x24;0x38;0x50;0x48;0x8b;0x44;0x24;0x38;
   0x50;0xe8;0x09;0x00;0x00;0x00;0x48;0x83;0xc4;0x10;0x5a;0xc3;
   0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_apply_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_fast_args_mc))));;

let HT_COMB_EXEC = X86_MK_EXEC_RULE ht_combine_mc;;

let HT_COMB_STACK_TAC =
  HT_ARGS_STACK_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE
   [ARITH_RULE `24+8=32`; ARITH_RULE `16+64=80`; ARITH_RULE `16+72=88`;
    WORD_RULE `word_add (word_sub s (word 8)) (word 56):int64 = word_add s (word 48)`;
    WORD_RULE `word_add (word_sub s (word 16)) (word 56):int64 = word_add s (word 40)`;
    WORD_RULE `word_add (word_sub s (word 24)) (word 16):int64 = word_sub s (word 8)`]);;

let HT_COMB_ARGS_TAC =
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_COMB_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_COMB_EXEC [1;2;3] THEN HT_COMB_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_combine_mc,HT_COMB_EXEC,285,ht_fast_args_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_FAST_ARGS)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`tys:int64 list`;`tb:int64`;`tms:int64 list`;
    `mb:int64`;`pc + 285`;`word_sub stack (word 16):int64`;`word(pc+11):int64`] 4 THENL
   [ASM_REWRITE_TAC[WORD_RULE
     `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`];ALL_TAC] THEN
  HT_COMB_STACK_TAC THEN
  FIRST_X_ASSUM (fun th ->
    if fst(strip_comb(concl th)) = `ht_args_result` then MP_TAC th else failwith "result") THEN
  ASM_REWRITE_TAC[ht_args_result] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_COMB_EXEC [5;6;7] THEN HT_COMB_STACK_TAC;;

let HT_COMB_VALID = prove
 (`!bs a tbl tys tb tms mb t p q tybase i j f x y k base ts cap heads pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\ LENGTH tms <= 2 EXP 61 /\
    ht_read_args (LENGTH tys) (LENGTH tms) (MAP val bs) = SOME(t,p,q) /\
    EL t tys = word y /\ EL p tms = ht_ref i (SUC f) /\ EL q tms = ht_ref j x /\
    i < 2 EXP 31 /\ j < 2 EXP 31 /\ SUC f < 2 EXP 31 /\ x < 2 EXP 31 /\ y < 2 EXP 31 /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    ALL (nonoverlapping (word_sub stack (word 88),88))
      [(word pc,LENGTH ht_combine_mc);(a,LENGTH bs);(tbl,512);(tb,8 * LENGTH tys);
       (mb,8 * LENGTH tms);(word_add tybase (word(16*f)),8)] /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_combine_mc);(word_sub stack (word 88),144)]
                              [(base,16*cap);(heads,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_combine_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = tybase /\
           read (memory :> bytes64 (word_add stack (word 24))) s = base /\
           read (memory :> bytes64 (word_add stack (word 32))) s = word(LENGTH ts) /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 48))) s = heads /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_arena tb tys s /\ ht_arena mb tms s /\
           read (memory :> bytes64 (word_add tybase (word(16*f)))) s = k /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RDX s = word y /\
           ht_intern_result (ht_term_hash cap) ts base heads (2 EXP 28)
            (if k = ht_pack 2 x y then ht_intern (ht_term_hash cap) cap ts (ht_pack 2 i j) else NONE) s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48));
                  memory :> bytes64 (word_sub stack (word 56));
                  memory :> bytes64 (word_sub stack (word 64));
                  memory :> bytes64 (word_sub stack (word 72));
                  memory :> bytes64 (word_sub stack (word 80));
                  memory :> bytes64 (word_sub stack (word 88));
                  memory :> bytes64 (word_add heads (word(8*ht_term_hash cap (ht_pack 2 i j))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  HT_COMB_ARGS_TAC THEN
  SUBGOAL_THEN
   `~(val(word_sub (word y) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `y < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_COMB_EXEC (8--15) THEN HT_COMB_STACK_TAC THEN
  X86_VSTEPS_TAC HT_COMB_EXEC [16] THEN
  SUBGOAL_THEN `read RAX s16 = heads` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_RULE
     `word_add (word_sub s (word 8)) (word 56):int64 = word_add s (word 48)`];ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s16" THEN X86_STEPS_TAC HT_COMB_EXEC [17] THEN HT_COMB_STACK_TAC THEN
  X86_VSTEPS_TAC HT_COMB_EXEC [18] THEN
  SUBGOAL_THEN `read RAX s18 = word cap` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_RULE
     `word_add (word_sub s (word 16)) (word 56):int64 = word_add s (word 40)`];ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s18" THEN X86_STEPS_TAC HT_COMB_EXEC [19;20] THEN HT_COMB_STACK_TAC THEN
  ASSUME_TAC(SPECL [`cap:num`;`ht_pack 2 i j`] HT_TERM_HASH_BOUND) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_combine_mc,HT_COMB_EXEC,75,ht_apply_mc,
    REWRITE_RULE[HT_STORAGE;ht_heads] HT_APPLY_SUBROUTINE)
   [`tybase:int64`;`i:num`;`j:num`;`f:num`;`x:num`;`y:num`;`k:int64`;
    `base:int64`;`ts:int64 list`;`cap:num`;`heads:int64`;
    `pc + 75`;`word_sub stack (word 32):int64`;`word(pc+66):int64`] 21 THENL
   [ASM_REWRITE_TAC[WORD_RULE
     `word_add (word_sub s (word 32)) (word 8):int64 = word_sub s (word 24)`;
     WORD_RULE `word_add (word_sub s (word 32)) (word 16):int64 = word_sub s (word 16)`];
    ALL_TAC] THEN
  HT_COMB_STACK_TAC THEN
  UNDISCH_TAC `ht_intern_result (ht_term_hash cap) ts base heads (2 EXP 28)
            (if k = ht_pack 2 x y then ht_intern (ht_term_hash cap) cap ts (ht_pack 2 i j) else NONE) s21` THEN
  SPEC_TAC (`if k = ht_pack 2 x y then ht_intern (ht_term_hash cap) cap ts (ht_pack 2 i j) else NONE`,
            `r:(int64 list#num)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_intern_result;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_COMB_EXEC [i] THEN HT_COMB_STACK_TAC) (22--24)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_COMB_INVALID = prove
 (`!bs a tbl tys tb tms mb base ts cap heads pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\ LENGTH tms <= 2 EXP 61 /\
    ht_read_args (LENGTH tys) (LENGTH tms) (MAP val bs) = NONE /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    ALL (nonoverlapping (word_sub stack (word 88),88))
      [(word pc,LENGTH ht_combine_mc);(a,LENGTH bs);(tbl,512);(tb,8 * LENGTH tys);
       (mb,8 * LENGTH tms)] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_combine_mc);(word_sub stack (word 88),144)]
                              [(base,16*cap);(heads,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_combine_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_arena tb tys s /\ ht_arena mb tms s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48));
                  memory :> bytes64 (word_sub stack (word 56));
                  memory :> bytes64 (word_sub stack (word 64));
                  memory :> bytes64 (word_sub stack (word 72));
                  memory :> bytes64 (word_sub stack (word 80));
                  memory :> bytes64 (word_sub stack (word 88))])`,
  HT_COMB_ARGS_TAC THEN X86_STEPS_TAC HT_COMB_EXEC [8;9] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
