(* Forward record framing. A successful read consumes exactly one LF. *)
needs "../../proof/walk.ml";;
needs "../../proof/types.ml";;

let ht_line_mc = define_assert_from_elf "ht_line_mc" "../line.o"
 ([0x31;0xc0;0x48;0x89;0xf2;0x48;0x85;0xd2;0x74;0x1f;0x48;0x0f;
   0xb6;0x0f;0x48;0xff;0xc7;0x48;0xff;0xca;0x48;0x83;0xf9;0x0a;
   0x74;0x16;0x48;0x83;0xe9;0x20;0x48;0x83;0xf9;0x5e;0x77;0x05;
   0x48;0xff;0xc0;0xeb;0xdc;0x48;0xc7;0xc0;0xff;0xff;0xff;0xff;
   0xc3]);;

let HT_LINE_EXEC = X86_MK_EXEC_RULE ht_line_mc;;

let ht_take_line = new_recursive_definition list_RECURSION
 `(ht_take_line [] = NONE) /\
  (ht_take_line (CONS (c:byte) bs) =
     if val c = 10 then SOME([],bs)
     else if ht_print (val c)
          then ht_bind (ht_take_line bs) (\p. SOME(CONS c (FST p),SND p))
          else NONE)`;;

let HT_LF = prove
 (`!c:byte. val c = 10 <=> c = word 10`,
  GEN_TAC THEN GEN_REWRITE_TAC (RAND_CONV) [GSYM VAL_EQ] THEN
  REWRITE_TAC[WORD_REDUCE_CONV `val(word 10:byte)`]);;

let HT_TAKE_LINE = prove
 (`!bs line rest. ht_take_line bs = SOME(line,rest) <=>
     bs = APPEND line (CONS (word 10) rest) /\ ALL ht_print (MAP val line)`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `line:byte list` list_CASES) THEN
  REWRITE_TAC[ht_take_line;option_DISTINCT;APPEND;NOT_CONS_NIL;ALL;MAP;CONS_11] THEN
  GEN_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ;PAIR_EQ;HT_BIND;HT_OPTION_GUARD;
     NOT_CONS_NIL;EXISTS_PAIR_THM] THEN ASM_MESON_TAC[HT_LF];
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[option_INJ;PAIR_EQ;NOT_CONS_NIL] THEN
      REWRITE_TAC[ht_print] THEN ASM_MESON_TAC[ARITH_RULE `~(32 <= 10)`];ALL_TAC] THEN
    ASM_REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;option_INJ;PAIR_EQ;CONS_11] THEN
    ASM_MESON_TAC[]]);;

let HT_LINE_PRINT = prove
 (`!c:byte. ~(val(word_sub (word_zx c) (word 32):int64) < 94) /\
            ~(val(word_sub (word_sub (word_zx c) (word 32)) (word 94):int64) = 0)
          <=> ~ht_print (val c)`,
  GEN_TAC THEN
  SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_SUB_CASES;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;
           VAL_WORD;ARITH;ht_print] THEN ARITH_TAC);;

let ht_line_result = new_recursive_definition option_RECURSION
 `(ht_line_result a n NONE s <=> read RAX s = word 18446744073709551615) /\
  (ht_line_result a n (SOME(p:byte list#byte list)) s <=>
     read RAX s = word(n + LENGTH(FST p)) /\
     read RDX s = word(LENGTH(SND p)) /\
     read RDI s = word_add a (word(SUC(LENGTH(FST p)))))`;;

let HT_LINE_ADVANCE = prove
 (`!h bs a n s. ~(val h = 10) /\ ht_print (val h) ==>
   (ht_line_result a n (ht_take_line (CONS h bs)) s <=>
    ht_line_result (word_add a (word 1)) (n+1) (ht_take_line bs) s)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_take_line] THEN
  MP_TAC(ISPEC `ht_take_line bs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_bind;ht_line_result;LENGTH;ADD1;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REWRITE_TAC[AC ADD_AC `n + m + 1 = (n+1) + m`; AC ADD_AC `(m+1)+1 = (1+1)+m`]);;

let ht_line_loop_spec =
 `!bs a n pc. LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_line_mc /\
           read RIP s = word(pc + 5) /\ read RDI s = a /\
           read RDX s = word(LENGTH bs) /\ read RAX s = word n /\ ht_input s a bs)
      (\s. read RIP s = word(pc + 48) /\ ht_line_result a n (ht_take_line bs) s)
      (MAYCHANGE [RIP;RAX;RDI;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_LINE_START_TAC =
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_LINE_EXEC [1] THEN
  SUBGOAL_THEN `~(val(word(SUC(LENGTH(t:byte list))):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC];ALL_TAC] THEN
  X86_STEPS_TAC HT_LINE_EXEC (2--6) THEN
  SUBGOAL_THEN `val(word_sub (word_zx (h:byte)) (word 10):int64) = 0 <=> val h = 10`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;ARITH;
             WORD_REDUCE_CONV `val(word 10:int64)`];ALL_TAC] THEN
  FIRST_ASSUM (fun th -> if concl th = `val(h:byte) = 10` || concl th = `~(val(h:byte) = 10)`
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) else failwith "lf") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`]);;

let HT_LINE_LOOP = prove
 (ht_line_loop_spec,
  REWRITE_TAC[SOME_FLAGS] THEN LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH] THEN DISCH_TAC THENL
   [REWRITE_TAC[ht_take_line;ht_line_result] THEN X86_SIM_TAC HT_LINE_EXEC [1;2;3];
    ALL_TAC] THEN
  ASM_CASES_TAC `val(h:byte) = 10` THENL
   [ASM_REWRITE_TAC[ht_take_line;ht_line_result;HT_INPUT_CONS;ht_input;LENGTH;
                    ADD_CLAUSES;ARITH_RULE `SUC 0 = 1`] THEN
    HT_LINE_START_TAC THEN X86_STEPS_TAC HT_LINE_EXEC [7] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `ht_print(val(h:byte))` THENL
   [ASM_SIMP_TAC[HT_LINE_ADVANCE] THEN
    ENSURES_SEQUENCE_TAC `pc + 5`
     `\s. read RDI s = word_add a (word 1) /\ read RDX s = word(LENGTH t) /\
          read RAX s = word (n+1) /\ ht_input s (word_add a (word 1)) t` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[HT_INPUT_CONS;ht_input] THEN HT_LINE_START_TAC THEN
      X86_STEPS_TAC HT_LINE_EXEC (7--10) THEN
  FIRST_ASSUM (fun th -> if concl th = `ht_print(val(h:byte))` || concl th = `~ht_print(val(h:byte))`
    then RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM;HT_LINE_PRINT;th]) else failwith "print") THEN
      X86_STEPS_TAC HT_LINE_EXEC [11;12] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ASM_REWRITE_TAC[ht_take_line;ht_line_result;HT_INPUT_CONS;ht_input] THEN
    HT_LINE_START_TAC THEN X86_STEPS_TAC HT_LINE_EXEC (7--10) THEN
  FIRST_ASSUM (fun th -> if concl th = `ht_print(val(h:byte))` || concl th = `~ht_print(val(h:byte))`
    then RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM;HT_LINE_PRINT;th]) else failwith "print") THEN
    X86_STEPS_TAC HT_LINE_EXEC [11] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let HT_LINE_SUBROUTINE = prove
 (`!bs a pc stack ra. LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_line_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs)] s /\ ht_input s a bs)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_line_result a 0 (ht_take_line bs) s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS;ht_input] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_LINE_EXEC [1;2] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_line_mc,HT_LINE_EXEC,0,ht_line_mc,REWRITE_RULE[ht_input] HT_LINE_LOOP)
   [`bs:byte list`;`a:int64`;`0`;`pc:num`] 3 THEN
  UNDISCH_TAC `ht_line_result a 0 (ht_take_line bs) s3` THEN
  MP_TAC(ISPEC `ht_take_line bs` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p:byte list#byte list` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ht_line_result] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_LINE_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
