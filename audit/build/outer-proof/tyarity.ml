(* A digit-led absolute slot with a bound of cap+1 is a magnitude
   in [0,cap]. The remaining input length bounds the iteration count. *)
needs "../outer-proof/tylookup.ml";;

let ht_tyarity_mc = define_assert_from_elf "ht_tyarity_mc" "../tyarity.o"
 ([0x48;0x85;0xf6;0x74;0x1d;0x48;0x0f;0xb6;0x07;0x48;0x0f;0xb6;
   0x04;0x02;0x48;0x83;0xf8;0x20;0x74;0x0e;0x48;0xff;0xc1;0xe8;
   0x0e;0x00;0x00;0x00;0x48;0x39;0xc2;0x72;0x01;0xc3;0x48;0xc7;
   0xc2;0xff;0xff;0xff;0xff;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_slot_mc))));;

let HT_TYARITY_EXEC = X86_MK_EXEC_RULE ht_tyarity_mc;;
let ht_tycount = new_definition
 `ht_tycount cap xs =
    if xs = [] \/ ~ht_digit(HD xs) then NONE else
    ht_bind (ht_decode_slot (SUC cap) xs)
      (\p. if FST p <= LENGTH(SND p) then SOME p else NONE)`;;

let HT_TYCOUNT = prove
 (`!cap xs n rest. SUC cap < 2 EXP 64 ==>
    (ht_tycount cap xs = SOME(n,rest) <=>
     ht_read_mag xs = SOME(n,rest) /\ n <= cap /\ n <= LENGTH rest)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_tycount;HT_READ_MAG] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_DISTINCT;ht_magnitude] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[DE_MORGAN_THM]) THEN
  REPEAT(FIRST_X_ASSUM (fun th -> if is_conj(concl th) then STRIP_ASSUME_TAC th else failwith "and")) THEN
  SUBGOAL_THEN `ht_short(HD xs) = 0 /\ ~(HD xs = 45)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ht_digit(HD xs)` THEN REWRITE_TAC[ht_digit] THEN
    DISCH_TAC THEN REWRITE_TAC[ht_short] THEN REPEAT(COND_CASES_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;HT_DECODE_SLOT;ht_abs_index;ht_index;
     option_INJ;PAIR_EQ;FST;SND;ARITH_RULE `~(0 = i+1)`] THEN
  EQ_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `SUC cap - 1 - d <= cap`];
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`n:num`;`rest:num list`] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `cap-n` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `SUC cap - 1 - (cap - n) = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

let ht_tyarity_spec =
 `!bs a tbl cap pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ SUC cap < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
      [(word pc,LENGTH ht_tyarity_mc);(a,LENGTH bs);(tbl,512)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tyarity_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word cap] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result (ht_tycount cap (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24))])`;;

let HT_TYARITY = prove
 (ht_tyarity_spec,
  REWRITE_TAC[ALL;fst HT_TYARITY_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;MAP;ht_tycount;ht_id_result] THEN
    REPEAT STRIP_TAC THEN X86_SIM_TAC HT_TYARITY_EXEC (1--4);ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(word(LENGTH(CONS (h:byte) t)):int64) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `n < 2 EXP 64 - 1 ==> n < 2 EXP 64`;
                 LENGTH_EQ_NIL;NOT_CONS_NIL];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `read (memory :> bytes8 a) s0 = (h:byte)` ASSUME_TAC THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH(CONS (h:byte) t))) s0 = CONS h t` THEN
    REWRITE_TAC[GSYM ht_input;HT_INPUT_CONS] THEN MESON_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_TYARITY_EXEC [1;2;3] THEN
  SUBGOAL_THEN `read (memory :> bytes8 (word_add tbl (word(val(h:byte))))) s3 =
                  word(ht_class (val h))` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC;ALL_TAC] THEN
  X86_VSTEPS_TAC HT_TYARITY_EXEC [4] THEN
  SUBGOAL_THEN `read RAX s4 = word(ht_class(val(h:byte)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES;WORD_VAL;HT_CLASS] THEN
    ASM_REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_8;ht_class] THEN
    MP_TAC(SPEC `val(h:byte)` HT_DIGIT) THEN CONV_TAC NUM_REDUCE_CONV THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[MOD_LT;ARITH_RULE `i < 32 ==> i < 256`] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s4" THEN X86_STEPS_TAC HT_TYARITY_EXEC [5] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_CLASS]) THEN
  ASM_CASES_TAC `ht_digit(val(h:byte))` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC; X86_STEPS_TAC HT_TYARITY_EXEC [6;7;8] THEN ENSURES_FINAL_STATE_TAC THEN
     ASM_REWRITE_TAC[ht_tycount;MAP;HD;NOT_CONS_NIL;ht_id_result]] THEN
  X86_STEPS_TAC HT_TYARITY_EXEC [6;7;8] THEN HT_PAIR_STACK_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD;GSYM ADD1]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_tyarity_mc,HT_TYARITY_EXEC,42,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`CONS (h:byte) t`;`a:int64`;`tbl:int64`;`SUC cap`;
    `pc+42`;`word_sub stack (word 8):int64`;`word(pc+28):int64`] 9 THEN
  HT_PAIR_STACK_TAC THEN
  MP_TAC(ISPEC `ht_decode_slot (SUC cap) (MAP val (CONS (h:byte) t))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_id_result (ht_decode_slot (SUC cap) (MAP val (CONS (h:byte) t))) s9` THEN
  ASM_REWRITE_TAC[ht_id_result;FST;SND] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `ht_tycount cap (MAP val (CONS (h:byte) t)) = NONE` ASSUME_TAC THENL
   [REWRITE_TAC[ht_tycount] THEN ASM_REWRITE_TAC[ht_bind;MAP_EQ_NIL;NOT_CONS_NIL;
     prove(`HD(MAP f (CONS h t)) = f h`,REWRITE_TAC[MAP;HD])];ALL_TAC] THEN
  SUBGOAL_THEN `?x:int64. read RAX s9 = x` (X_CHOOSE_TAC `x:int64`) THENL [MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word 18446744073709551615:int64) < val(x:int64))` ASSUME_TAC THENL
   [MP_TAC (ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_TYARITY_EXEC (10--12) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_id_result];ALL_TAC] THEN
  SUBGOAL_THEN `ht_tycount cap (MAP val (CONS (h:byte) t)) =
      (if p1 <= LENGTH(p2:num list) then SOME(p1,p2) else NONE)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_tycount] THEN ASM_REWRITE_TAC[ht_bind;MAP_EQ_NIL;NOT_CONS_NIL;
     prove(`HD(MAP f (CONS h t)) = f h`,REWRITE_TAC[MAP;HD])];ALL_TAC] THEN
  FIRST_ASSUM (fun h -> MP_TAC (MATCH_MP HT_ABS_INDEX (REWRITE_RULE[HT_DECODE_SLOT] h))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX)
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_distance]))) THEN
  SUBGOAL_THEN `val(word(LENGTH(p2:num list)):int64) = LENGTH p2 /\ val(word p1:int64) = p1`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_MAP]) THEN REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_TYARITY_EXEC [10] THEN ASM_CASES_TAC `LENGTH(p2:num list) < p1` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_TYARITY_EXEC [11;12;13];X86_STEPS_TAC HT_TYARITY_EXEC [11;12]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT;ht_id_result]);;
