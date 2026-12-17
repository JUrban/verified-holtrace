(* The payload of e and f is one type reference and two term references. *)
needs "../../proof/pair.ml";;

let ht_args_mc = define_assert_from_elf "ht_args_mc" "../args.o"
 ([0x41;0x51;0x52;0x48;0x8d;0x04;0x37;0x50;0xe8;0x57;0x00;0x00;
   0x00;0x5f;0x48;0x89;0xd6;0x5a;0x59;0x48;0x83;0xfe;0xff;0x74;
   0x15;0x48;0x29;0xf7;0x4c;0x8b;0x44;0x24;0x08;0x50;0xe8;0x0f;
   0x00;0x00;0x00;0x48;0x85;0xd2;0x5a;0x75;0x01;0xc3;0x48;0xc7;
   0xc2;0xff;0xff;0xff;0xff;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_pair_mc))));;

let HT_ARGS_EXEC = X86_MK_EXEC_RULE ht_args_mc;;

let ht_read_args = new_definition
 `ht_read_args m n xs =
    ht_bind (ht_read_index m xs)
      (\t. ht_bind (ht_read_pair n (SND t))
        (\p. if SND(SND p) = [] then SOME(FST t,FST p,FST(SND p)) else NONE))`;;

let HT_READ_ARGS = prove
 (`!m n xs t i j. ht_read_args m n xs = SOME(t,i,j) <=>
    ?ys. ht_index m xs t ys /\ ht_indices n [i;j] ys []`,
  REWRITE_TAC[ht_read_args;HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;
              HT_READ_INDEX;HT_READ_PAIR;option_INJ;PAIR_EQ] THEN MESON_TAC[]);;

let ht_args_result = new_recursive_definition option_RECURSION
 `(ht_args_result tys tms NONE s <=> read RDX s = word 18446744073709551615) /\
  (ht_args_result tys tms (SOME (p:num#num#num)) s <=>
    read RDX s = EL (FST p) tys /\
    read RAX s = EL (FST(SND p)) tms /\ read RCX s = EL (SND(SND p)) tms)`;;

let HT_ARGS_STACK_TAC =
  HT_PAIR_STACK_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE
    [ARITH_RULE `32+16=48`; ARITH_RULE `32+8=40`;
     ARITH_RULE `16+24=40`; ARITH_RULE `16+32=48`; ARITH_RULE `16+40=56`;
     ARITH_RULE `16+48=64`; ARITH_RULE `16+56=72`]);;

let HT_ARGS_POP_TAC =
  HT_ARGS_STACK_TAC THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_ARGS_EXEC [i] THEN HT_ARGS_STACK_TAC) (7--12));;

let HT_ARGS_SUBROUTINE = prove
 (`!bs a tbl tys base tms arena pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\ LENGTH tms <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 72),72))
      [(word pc,LENGTH ht_args_mc); (a,LENGTH bs); (tbl,512); (base,8 * LENGTH tys);
       (arena,8 * LENGTH tms)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_args_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = arena /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);base;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena base tys s /\ ht_arena arena tms s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_args_result tys tms (ht_read_args (LENGTH tys) (LENGTH tms) (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48));
                  memory :> bytes64 (word_sub stack (word 56));
                  memory :> bytes64 (word_sub stack (word 64));
                  memory :> bytes64 (word_sub stack (word 72))])`,
  REWRITE_TAC[ALL;fst HT_ARGS_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ARGS_EXEC [1;2;3;4;5] THEN
  HT_ARGS_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_args_mc,HT_ARGS_EXEC,100,ht_fetch_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_FETCH_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`tys:int64 list`;`base:int64`;
    `pc + 100`;`word_sub stack (word 32):int64`;`word(pc+13):int64`] 6 THEN
  ASM_CASES_TAC `ht_read_index (LENGTH(tys:int64 list)) (MAP val (bs:byte list)) = NONE` THENL
   [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;ht_fetch_result]) THEN
                            ASSUME_TAC th) THEN
    HT_ARGS_POP_TAC THEN
    X86_STEPS_TAC HT_ARGS_EXEC [13;14] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_read_args;ht_bind;ht_args_result];ALL_TAC] THEN
  SUBGOAL_THEN
   `?i ys. ht_read_index (LENGTH(tys:int64 list)) (MAP val (bs:byte list)) = SOME(i,ys)`
   (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_read_index (LENGTH(tys:int64 list)) (MAP val (bs:byte list)) = NONE)` THEN
    SPEC_TAC (`ht_read_index (LENGTH(tys:int64 list)) (MAP val (bs:byte list))`,
              `p:(num#num list)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ds:byte list`
    (X_CHOOSE_THEN `zs:byte list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
     o MATCH_MP HT_READ_TRAIL) THEN
  SUBGOAL_THEN `LENGTH (zs:byte list) < 2 EXP 64 - 1` ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (bs:byte list) < 2 EXP 64 - 1` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;ALL_TAC] THEN
  UNDISCH_TAC `ht_fetch_result tys (ht_read_index (LENGTH tys) (MAP val (bs:byte list))) s6` THEN
  ASM_REWRITE_TAC[ht_fetch_result;LENGTH_MAP] THEN STRIP_TAC THEN
  HT_ARGS_POP_TAC THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(zs:byte list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_ARGS_EXEC [13;14;15;16] THEN HT_ARGS_STACK_TAC THEN
  SUBGOAL_THEN
   `word_sub (word_add a (word (LENGTH (APPEND (ds:byte list) zs))))
             (word (LENGTH zs)):int64 = word_add a (word(LENGTH ds))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN
   `ht_input s16 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s16 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stack (word 72):int64,72)
     (word_add a (word(LENGTH (ds:byte list))):int64,LENGTH(zs:byte list))` ASSUME_TAC THENL
   [UNDISCH_TAC `nonoverlapping (word_sub stack (word 72):int64,72) (a:int64,LENGTH(bs:byte list))` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_args_mc,HT_ARGS_EXEC,54,ht_pair_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_PAIR_SUBROUTINE)
   [`zs:byte list`;`word_add a (word(LENGTH(ds:byte list))):int64`;`tbl:int64`;
    `tms:int64 list`;`arena:int64`;`pc + 54`;`word_sub stack (word 16):int64`;
    `word(pc+39):int64`] 17 THEN
  HT_ARGS_STACK_TAC THEN
  UNDISCH_TAC `bs = APPEND (ds:byte list) zs` THEN DISCH_THEN (fun th -> REWRITE_TAC[GSYM th]) THEN
  UNDISCH_TAC `ht_pair_result tms
     (ht_read_pair (LENGTH tms) (MAP val (zs:byte list))) s17` THEN
  ASM_REWRITE_TAC[ht_read_args;ht_bind] THEN
  ASM_CASES_TAC `ht_read_pair (LENGTH(tms:int64 list)) (MAP val (zs:byte list)) = NONE` THENL
   [ASM_REWRITE_TAC[ht_pair_result;ht_bind;ht_args_result] THEN DISCH_TAC THEN
    X86_STEPS_TAC HT_ARGS_EXEC [18;19] THEN HT_ARGS_STACK_TAC THEN
    X86_STEPS_TAC HT_ARGS_EXEC [20;21;22] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `?p q us. ht_read_pair (LENGTH(tms:int64 list)) (MAP val (zs:byte list)) = SOME(p,q,us)`
   (X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
     (X_CHOOSE_THEN `us:num list` ASSUME_TAC))) THENL
   [UNDISCH_TAC `~(ht_read_pair (LENGTH(tms:int64 list)) (MAP val (zs:byte list)) = NONE)` THEN
    SPEC_TAC (`ht_read_pair (LENGTH(tms:int64 list)) (MAP val (zs:byte list))`,
              `p:(num#num#num list)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LENGTH_MAP] o
               MATCH_MP HT_INDICES o REWRITE_RULE[HT_READ_PAIR]) THEN
  ASM_REWRITE_TAC[ht_pair_result;ht_bind] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_ARGS_EXEC [18;19] THEN HT_ARGS_STACK_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(us:num list)):int64) = LENGTH us`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th;LENGTH_EQ_NIL])) THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `us:num list = []` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[ht_args_result] THENL
   [X86_STEPS_TAC HT_ARGS_EXEC [20;21];
    X86_STEPS_TAC HT_ARGS_EXEC [20;21;22]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
