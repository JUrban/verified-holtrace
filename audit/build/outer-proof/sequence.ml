(* System V entry for a reference list. *)
needs "../outer-proof/series.ml";;

let ht_sequence_mc = define_assert_from_elf "ht_sequence_mc" "../sequence.o"
 ([0x53;0x55;0x41;0x54;0x41;0x55;0x41;0x56;0x41;0x57;0x48;0x8d;
   0x1c;0x37;0x31;0xed;0x49;0x89;0xd4;0x49;0x89;0xcd;0x4d;0x89;
   0xc6;0x4d;0x89;0xcf;0xe8;0x0b;0x00;0x00;0x00;0x41;0x5f;0x41;
   0x5e;0x41;0x5d;0x41;0x5c;0x5d;0x5b;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_series_mc))));;

let HT_SEQUENCE_EXEC = X86_MK_EXEC_RULE ht_sequence_mc;;

let ht_sequence_spec =
 `!bs a tbl n base cap pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\ cap <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 80),80))
      [(word pc,LENGTH ht_sequence_mc);(a,LENGTH bs);(tbl,512)] /\
    ALL (nonoverlapping (base,8*cap))
      [(word pc,LENGTH ht_sequence_mc);(a,LENGTH bs);(tbl,512);(word_sub stack (word 80),88)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sequence_mc /\ read RIP s = word pc /\
           read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word n;base;word cap] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_series_result base (ht_series_out n cap [] (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 80),80);
                  memory :> bytes(base,8*cap)])`;;

let HT_SERIES_START =
  let vs,_ = strip_forall ht_series_spec in
  let ws = `ws:int64 list` in
  GENL (subtract vs [ws]) (REWRITE_RULE[ht_series_room;ht_series_ready;ht_series_frame;ALL;
    ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;LENGTH;LE_0;LT]
    (SPEC `[]:int64 list` (GEN ws (SPEC_ALL HT_SERIES_LOOP))));;

let HT_SEQUENCE_SUBROUTINE = prove
 (ht_sequence_spec,
  REWRITE_TAC[ALL;fst HT_SEQUENCE_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const r)) r)
    (dest_list `[RBX;RBP;R12;R13;R14;R15]`) THEN
  ENSURES_INIT_TAC "s0" THEN
  ht_wrap_push_tac HT_SEQUENCE_EXEC 3 THEN
  X86_STEPS_TAC HT_SEQUENCE_EXEC (7--13) THEN HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_sequence_mc,HT_SEQUENCE_EXEC,44,ht_series_mc,HT_SERIES_START)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;`base:int64`;`cap:num`;
    `pc+44`;`word_sub stack (word 56):int64`;`word(pc+33):int64`] 14 THEN
  UNDISCH_TAC `ht_series_result base (ht_series_out n cap [] (MAP val (bs:byte list))) s14` THEN
  MP_TAC(ISPEC `ht_series_out n cap [] (MAP val (bs:byte list))` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `ws:int64 list` SUBST1_TAC)) THEN
  REWRITE_TAC[ht_series_result;ht_arena] THEN STRIP_TAC THEN
  HT_WRAP_STACK_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_wrap_offset 7 1;ht_wrap_offset 6 1]) THEN
  EVERY(map (fun i ->
    X86_STEPS_TAC HT_SEQUENCE_EXEC [i] THEN HT_PAIR_STACK_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_wrap_offset 6 1]))
    (15--20)) THEN
  X86_STEPS_TAC HT_SEQUENCE_EXEC [21] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 80);;

let HT_SEQUENCE_RESULT = prove
 (`!n cap xs base s. cap <= 2 EXP 61 /\
    ht_series_result base (ht_series_out n cap [] xs) s ==>
    (read RAX s = word 18446744073709551615 <=>
     ~(?ids. ht_slot_list n xs = SOME ids /\ LENGTH ids <= cap)) /\
    (!ids. ht_slot_list n xs = SOME ids /\ LENGTH ids <= cap ==>
           read RAX s = word(LENGTH ids) /\
           ht_arena base (REVERSE (MAP word ids)) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_series_out] THEN
  MP_TAC(ISPEC `ht_slot_list n xs` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `ids:num list` SUBST1_TAC)) THEN
  REWRITE_TAC[ht_bind;LENGTH;APPEND_NIL;ADD_CLAUSES;option_DISTINCT;option_INJ;
              UNWIND_THM1;UNWIND_THM2;ht_series_result] THEN
  REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_series_result;LENGTH_REVERSE;LENGTH_MAP]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IMP_CONJ;FORALL_UNWIND_THM1;FORALL_UNWIND_THM2] THEN
  SUBGOAL_THEN `LENGTH(ids:num list) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
