(* Check the complete payload of an f declaration, using the same
   arguments and returned pair as ht_comb32. *)
needs "../../proof/declaration.ml";;

needs "../../proof/fast_args.ml";;

let ht_abs_mc = define_assert_from_elf "ht_abs_mc" "../abs.o"
 ([0x48;0x8b;0x44;0x24;0x08;0x50;0xe8;0xef;0x00;0x00;0x00;0x48;
   0x83;0xc4;0x08;0x48;0x83;0xfa;0xff;0x74;0x6f;0x89;0xc7;0x48;
   0xc1;0xe7;0x1f;0x89;0xce;0x48;0x01;0xf7;0x49;0xb8;0x00;0x00;
   0x00;0x00;0x00;0x00;0x00;0x80;0x4c;0x01;0xc7;0x48;0x8d;0x74;
   0x12;0xfe;0x4c;0x8b;0x4c;0x24;0x10;0x49;0x3b;0x3c;0xf1;0x75;
   0x47;0x48;0xc1;0xe8;0x20;0x48;0x8b;0x7c;0x24;0x18;0x48;0x8d;
   0x74;0x00;0xfe;0x4c;0x8b;0x04;0xf7;0x49;0xc1;0xe8;0x3e;0x75;
   0x2f;0x48;0xc1;0xe9;0x20;0x48;0xc1;0xe0;0x1f;0x48;0x01;0xc1;
   0x49;0xb8;0x00;0x00;0x00;0x00;0x00;0x00;0x00;0xc0;0x4c;0x01;
   0xc1;0x48;0x8b;0x74;0x24;0x20;0x4c;0x8b;0x44;0x24;0x30;0x52;
   0x48;0x8b;0x54;0x24;0x30;0xe8;0x05;0x00;0x00;0x00;0x5a;0xc3;
   0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_near_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_fast_args_mc))));;

let HT_ABS_EXEC = X86_MK_EXEC_RULE ht_abs_mc;;

let HT_ABS_ARGS_TAC =
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_ABS_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ABS_EXEC [1;2;3] THEN HT_COMB_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_abs_mc,HT_ABS_EXEC,250,ht_fast_args_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_FAST_ARGS)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`tys:int64 list`;`tb:int64`;`tms:int64 list`;
    `mb:int64`;`pc + 250`;`word_sub stack (word 16):int64`;`word(pc+11):int64`] 4 THENL
   [ASM_REWRITE_TAC[WORD_RULE
     `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`];ALL_TAC] THEN
  HT_COMB_STACK_TAC THEN
  FIRST_X_ASSUM (fun th ->
    if fst(strip_comb(concl th)) = `ht_args_result` then MP_TAC th else failwith "result") THEN
  ASM_REWRITE_TAC[ht_args_result] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_ABS_EXEC [5;6;7] THEN HT_COMB_STACK_TAC;;

let HT_ABS_INVALID = prove
 (subst [`ht_abs_mc`,`ht_combine_mc`] (concl HT_COMB_INVALID),
  HT_ABS_ARGS_TAC THEN X86_STEPS_TAC HT_ABS_EXEC [8;9] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ABS_VALID = prove
 (`!bs a tbl tys tb tms mb t p q tybase i j f x y k v base ts cap heads pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\ LENGTH tms <= 2 EXP 61 /\
    ht_read_args (LENGTH tys) (LENGTH tms) (MAP val bs) = SOME(t,p,q) /\
    EL t tys = word (SUC y) /\ EL p tms = ht_ref (SUC i) f /\ EL q tms = ht_ref j x /\
    SUC i < 2 EXP 31 /\ j < 2 EXP 31 /\ f < 2 EXP 31 /\ x < 2 EXP 31 /\ SUC y < 2 EXP 31 /\
    i < LENGTH ts /\ LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    ALL (nonoverlapping (word_sub stack (word 88),88))
      [(word pc,LENGTH ht_abs_mc);(a,LENGTH bs);(tbl,512);(tb,8 * LENGTH tys);
       (mb,8 * LENGTH tms);(word_add tybase (word(16*y)),8);(word_add base (word(16*i)),8)] /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_abs_mc);(word_sub stack (word 88),144)]
                              [(base,16*cap);(heads,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_abs_mc /\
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
           read (memory :> bytes64 (word_add base (word(16*i)))) s = v /\
           read (memory :> bytes64 (word_add tybase (word(16*y)))) s = k /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RDX s = word (SUC y) /\
           ht_intern_result (ht_term_hash cap) ts base heads (2 EXP 28)
            (if k = ht_pack 2 f x /\ val(word_ushr v 62) = 0 then ht_intern (ht_term_hash cap) cap ts (ht_pack 3 (SUC i) j) else NONE) s)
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
                  memory :> bytes64 (word_add heads (word(8*ht_term_hash cap (ht_pack 3 (SUC i) j))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  HT_ABS_ARGS_TAC THEN
  SUBGOAL_THEN
   `~(val(word_sub (word (SUC y)) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `SUC y < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `y < 2 EXP 60 /\ i < 2 EXP 60` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_ABS_EXEC (8--10) THEN
  MAP_EVERY (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th)
   [MATCH_MP HT_REF_HALVES (CONJ (ASSUME `SUC i < 2 EXP 31`) (ASSUME `f < 2 EXP 31`));
    MATCH_MP HT_REF_HALVES (CONJ (ASSUME `j < 2 EXP 31`) (ASSUME `x < 2 EXP 31`));
    MATCH_MP HT_PAIR_OFFSET (ASSUME `y < 2 EXP 60`);
    MATCH_MP HT_PAIR_OFFSET (ASSUME `i < 2 EXP 60`)] THEN
  X86_STEPS_TAC HT_ABS_EXEC (11--15) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_PAIR_OFFSET (ASSUME `y < 2 EXP 60`)]) THEN
  STRIP_ASSUME_TAC (MATCH_MP HT_PAIR_OFFSET (ASSUME `y < 2 EXP 60`)) THEN
  X86_STEPS_TAC HT_ABS_EXEC [16] THEN
  SUBGOAL_THEN
   `(val(word_sub (word_add (word_add (word_shl (word f) 31) (word x))
                (word 9223372036854775808)) k:int64) = 0 <=> k = ht_pack 2 f x)`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ;WORD_SHL_WORD;GSYM WORD_ADD;ht_pack] THEN
    GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `k = ht_pack 2 f x` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC; X86_STEPS_TAC HT_ABS_EXEC [17;18;19] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_intern_result;HT_STORAGE;ht_heads]] THEN
  X86_STEPS_TAC HT_ABS_EXEC [17;18;19] THEN
  X86_STEPS_TAC HT_ABS_EXEC [20;21;22] THEN
  ASM_CASES_TAC `val(word_ushr (v:int64) 62) = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC; X86_STEPS_TAC HT_ABS_EXEC [23;24;25] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_intern_result;HT_STORAGE;ht_heads]] THEN
  X86_STEPS_TAC HT_ABS_EXEC (23--30) THEN
  SUBGOAL_THEN
   `word_add (word_add (word j) (word_shl (word (SUC i)) 31))
      (word 13835058055282163712) = ht_pack 3 (SUC i) j`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_SHL_WORD;GSYM WORD_ADD;ht_pack] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  X86_STEPS_TAC HT_ABS_EXEC [31] THEN
  X86_VSTEPS_TAC HT_ABS_EXEC [32] THEN
  SUBGOAL_THEN `read RDX s32 = word cap` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_RULE
     `word_add (word_sub s (word 8)) (word 48):int64 = word_add s (word 40)`];ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s32" THEN X86_STEPS_TAC HT_ABS_EXEC [33] THEN HT_COMB_STACK_TAC THEN
  ASSUME_TAC(SPECL [`cap:num`;`ht_pack 3 (SUC i) j`] HT_TERM_HASH_BOUND) THEN
  SUBGOAL_THEN `cap <= 2 EXP 60` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~(val(ht_pack 3 (SUC i) j) < 2 EXP 63)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_UPPER_PACK THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_abs_mc,HT_ABS_EXEC,135,ht_near_mc,
     REWRITE_RULE[HT_STORAGE;ht_heads] HT_TERM_PAIR)
   [`ts:int64 list`;`ht_pack 3 (SUC i) j`;`base:int64`;`cap:num`;`heads:int64`;
    `pc + 135`;`word_sub stack (word 16):int64`;`word(pc+130):int64`] 34 THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`]) THEN
  UNDISCH_TAC `ht_intern_result (ht_term_hash cap) ts base heads (2 EXP 28)
                (ht_intern (ht_term_hash cap) cap ts (ht_pack 3 (SUC i) j)) s34` THEN
  SPEC_TAC (`ht_intern (ht_term_hash cap) cap ts (ht_pack 3 (SUC i) j)`,`r:(int64 list#num)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_intern_result;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_ABS_EXEC [i] THEN HT_COMB_STACK_TAC) [35;36]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
