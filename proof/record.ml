(* Dispatch one nonempty record. *)
needs "../../proof/record_step.ml";;
needs "../../proof/pair.ml";;

let ht_record_mc = define_assert_from_elf "ht_record_mc" "../record.o"
 ([0x49;0x89;0xf8;0xe8;0x1e;0x00;0x00;0x00;0x48;0x83;0xf8;0xff;
   0x74;0x15;0x48;0x85;0xc0;0x74;0x10;0x48;0x89;0xf9;0x49;0x8d;
   0x78;0x01;0x48;0x8d;0x70;0xff;0x49;0x0f;0xb6;0x00;0xc3;0x31;
   0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_line_mc))));;

let HT_RECORD_EXEC = X86_MK_EXEC_RULE ht_record_mc;;

let ht_record_result = new_recursive_definition option_RECURSION
 `(ht_record_result a NONE s <=> read RAX s = word 0) /\
  (ht_record_result a (SOME(p:byte#byte list#byte list)) s <=>
     read RAX s = word_zx (FST p) /\
     read RDI s = word_add a (word 1) /\
     read RSI s = word(LENGTH(FST(SND p))) /\
     read RCX s = word_add a (word(2 + LENGTH(FST(SND p)))) /\
     read RDX s = word(LENGTH(SND(SND p))))`;;

let ht_record_spec =
 `!bs a pc stack ra.
    LENGTH bs < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc,LENGTH ht_record_mc); (a,LENGTH bs)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_record_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs)] s /\ ht_input s a bs)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_record_result a (ht_take_record bs) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))])`;;

let HT_RECORD_SUBROUTINE = prove
 (ht_record_spec,
  REWRITE_TAC[ALL;fst HT_RECORD_EXEC;C_ARGUMENTS;SOME_FLAGS;ht_input] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_RECORD_EXEC [1;2] THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_record_mc,HT_RECORD_EXEC,38,ht_line_mc,REWRITE_RULE[ht_input] HT_LINE_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`pc + 38`;`word_sub stack (word 8):int64`;`word(pc+8):int64`] 3 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_line_result a 0 (ht_take_line bs) s3` THEN
  REWRITE_TAC[ht_take_record] THEN
  MP_TAC(ISPEC `ht_take_line bs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ys:byte list` (X_CHOOSE_THEN `rest:byte list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[ht_line_result;ht_bind;FST;SND;ADD_CLAUSES] THENL
   [DISCH_TAC THEN X86_STEPS_TAC HT_RECORD_EXEC (4--7) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_record_result];ALL_TAC] THEN
  MP_TAC(ISPEC `ys:byte list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `c:byte` (X_CHOOSE_THEN `xs:byte list` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[LENGTH;NOT_CONS_NIL;HD;TL] THEN STRIP_TAC THENL
   [X86_STEPS_TAC HT_RECORD_EXEC (4--9) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_record_result];ALL_TAC] THEN
  UNDISCH_TAC `ht_take_line bs = SOME(CONS c xs,rest)` THEN
  REWRITE_TAC[HT_TAKE_LINE;APPEND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `SUC (LENGTH (xs:byte list)) < 2 EXP 64 - 1` ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (bs:byte list) < 2 EXP 64` THEN
    ASM_REWRITE_TAC[LENGTH;LENGTH_APPEND] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes8 a) s3 = c` ASSUME_TAC THENL
   [UNDISCH_TAC `read (memory :> bytelist (a,LENGTH bs)) s3 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_CONS] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub (word(SUC(LENGTH(xs:byte list))))
                              (word 18446744073709551615):int64) = 0) /\
                ~(val(word(SUC(LENGTH(xs:byte list))):int64) = 0)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `SUC (LENGTH(xs:byte list)) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_RECORD_EXEC (4--12) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_record_result;FST;SND] THEN
  REWRITE_TAC[ARITH_RULE `SUC(SUC n) = 2 + n`;ADD1;WORD_ADD;GSYM WORD_ADD_ASSOC] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0]);;
