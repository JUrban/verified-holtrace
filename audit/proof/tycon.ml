(* Pure b declarations. Zero and one are valid keys, all ones is failure. *)
needs "../../proof/fun.ml";;

let ht_tycon_mc = define_assert_from_elf "ht_tycon_mc" "../tycon.o"
 ([0x48;0x83;0xfe;0x06;0x72;0x2e;0x48;0x0f;0xb6;0x07;0x48;0x83;
   0xf8;0x32;0x75;0x50;0x48;0x0f;0xb6;0x47;0x01;0x4c;0x0f;0xb6;
   0x0c;0x02;0x49;0x83;0xf9;0x20;0x75;0x40;0x48;0xff;0xc7;0x48;
   0xff;0xce;0x48;0x83;0xf8;0x20;0x75;0x3c;0x48;0xff;0xc7;0x48;
   0xff;0xce;0xeb;0x34;0xe8;0x77;0x00;0x00;0x00;0x48;0xb9;0x6c;
   0x6f;0x6f;0x62;0x30;0x01;0x00;0x00;0x48;0x39;0xc8;0x74;0x15;
   0x48;0xb9;0x64;0x6e;0x69;0x30;0x01;0x00;0x00;0x00;0x48;0x39;
   0xc8;0x75;0x09;0xb8;0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;0xc3;
   0x48;0xc7;0xc0;0xff;0xff;0xff;0xff;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_fun_mc))));;

let HT_TYCON_EXEC = X86_MK_EXEC_RULE ht_tycon_mc;;

let HT_ARITY_TWO = prove
 (`!x y ys zs. ht_magnitude (CONS x (CONS y ys)) 2 zs <=>
    x = 50 /\ ~ht_digit y /\ zs = if y = 32 then ys else CONS y ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_magnitude;ht_scan;HD;TL;NOT_CONS_NIL;
    MULT_CLAUSES;ADD_CLAUSES;ARITH_RULE `2 < 2 EXP 64`] THEN
  ASM_CASES_TAC `ht_digit x` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;ASM_MESON_TAC[ARITH_RULE `48 <= 50 /\ 50 <= 57`;ht_digit]] THEN
  ASM_CASES_TAC `ht_digit y` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(X_CHOOSE_THEN `ws:num list` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`ys:num list`;`32 * ht_value x + ht_value y`] HT_SCAN) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `x = 48` THENL
     [SUBGOAL_THEN `ws = CONS (y:num) ys` SUBST1_TAC THENL
       [ASM_MESON_TAC[];REWRITE_TAC[LENGTH] THEN ARITH_TAC];
      UNDISCH_TAC `~(x = 48)` THEN UNDISCH_TAC `ht_digit x` THEN
      REWRITE_TAC[ht_digit;ht_value] THEN ARITH_TAC];
    UNDISCH_TAC `ht_digit x` THEN
    REWRITE_TAC[PAIR_EQ;GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2;HD;TL;NOT_CONS_NIL] THEN
    REWRITE_TAC[ht_digit;ht_value] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let ht_tycon_key = new_definition
 `ht_tycon_key tys xs =
    if xs = ht_text "0bool" then SOME(word 0:int64)
    else if xs = ht_text "0ind" then SOME(word 1)
    else ht_bind (ht_read_mag xs)
      (\p. if FST p = 2 then ht_fun_key tys (SND p) else NONE)`;;

let HT_TYCON_SHORT = prove
 (`!tys xs. LENGTH xs < 6 ==>
     ht_tycon_key tys xs =
       if xs = ht_text "0bool" then SOME(word 0:int64)
       else if xs = ht_text "0ind" then SOME(word 1)
       else NONE`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_tycon_key] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  SUBGOAL_THEN `!k:int64. ~(ht_bind (ht_read_mag xs)
      (\p. if FST p = 2 then ht_fun_key tys (SND p) else NONE) = SOME k)`
    (fun th -> MP_TAC th THEN SPEC_TAC
     (`ht_bind (ht_read_mag xs)
      (\p. if FST p = 2 then ht_fun_key tys (SND p) else NONE)`,`w:int64 option`) THEN
     MATCH_MP_TAC option_INDUCT THEN MESON_TAC[]) THEN
  REWRITE_TAC[ht_fun_key;HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;
              HT_READ_MAG;HT_READ_PAIR] THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_MAGNITUDE_PROGRESS) THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_INDICES) THEN
  ASM_REWRITE_TAC[ht_text;LENGTH_MAP;LENGTH] THEN ASM_ARITH_TAC);;

let HT_TYCON_LONG = prove
 (`!tys x y ys. 6 <= LENGTH (CONS x (CONS y ys)) ==>
    ht_tycon_key tys (CONS x (CONS y ys)) =
      if x = 50 /\ ~ht_digit y
      then ht_fun_key tys (if y = 32 then ys else CONS y ys)
      else NONE`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(CONS x (CONS y ys) = ht_text "0bool") /\
                ~(CONS x (CONS y ys) = ht_text "0ind")` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `LENGTH:num list->num`) THEN
    REWRITE_TAC[ht_text;LENGTH_MAP;LENGTH] THEN
    UNDISCH_TAC `6 <= LENGTH(CONS x (CONS y (ys:num list)))` THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_tycon_key] THEN
  MATCH_MP_TAC (MESON[cases "option"]
    `(!k:int64. (w = SOME k <=> z = SOME k)) ==> (w = z)`) THEN
  REWRITE_TAC[HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;HT_READ_MAG] THEN
  MESON_TAC[HT_ARITY_TWO]);;

let HT_BOOL_TEXT = GEN `zs:byte list` (ht_keyword [48;98;111;111;108]);;
let HT_IND_TEXT = GEN `zs:byte list` (ht_keyword [48;105;110;100]);;

let ht_tycon_spec =
 `!bs a tbl tys base pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 72),72))
      [(word pc,LENGTH ht_tycon_mc); (a,LENGTH bs); (tbl,512); (base,8 * LENGTH tys)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tycon_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);base] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena base tys s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = ht_key_word(ht_tycon_key tys (MAP val bs)))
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
                  memory :> bytes64 (word_sub stack (word 72))])`;;

let HT_TYCON_SUBROUTINE = prove
 (ht_tycon_spec,
  REWRITE_TAC[ALL;fst HT_TYCON_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TYCON_EXEC [1] THEN
  SUBGOAL_THEN `val(word(LENGTH(bs:byte list)):int64) = LENGTH bs`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(bs:byte list) < 6` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [SUBGOAL_THEN `LENGTH (bs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[HT_TYCON_SHORT;LENGTH_MAP] THEN
    REWRITE_TAC[ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV THEN
    X86_STEPS_TAC HT_TYCON_EXEC [2;3] THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_tycon_mc,HT_TYCON_EXEC,176,ht_token_mc,REWRITE_RULE[ht_input] HT_TOKEN_SUBROUTINE)
     [`bs:byte list`;`a:int64`;`pc + 176`;
      `word_sub stack (word 8):int64`;`word(pc+57):int64`] 4 THEN
    HT_ARGS_STACK_TAC THEN
    X86_STEPS_TAC HT_TYCON_EXEC [5;6] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_BOOL_TEXT]) THEN
    ASM_CASES_TAC `MAP val (bs:byte list) = [48;98;111;111;108]` THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
     [X86_STEPS_TAC HT_TYCON_EXEC [7;8;9] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[ht_key_word];ALL_TAC] THEN
    X86_STEPS_TAC HT_TYCON_EXEC [7;8;9] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_IND_TEXT]) THEN
    ASM_CASES_TAC `MAP val (bs:byte list) = [48;105;110;100]` THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_TYCON_EXEC [10;11;12] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_key_word];ALL_TAC] THEN
  SUBGOAL_THEN `?x y ys. bs = CONS (x:byte) (CONS y ys)`
    (X_CHOOSE_THEN `x:byte` (X_CHOOSE_THEN `y:byte` (X_CHOOSE_THEN `ys:byte list` SUBST_ALL_TAC))) THENL
   [UNDISCH_TAC `~(LENGTH (bs:byte list) < 6)` THEN
    STRUCT_CASES_TAC (ISPEC `bs:byte list` list_CASES) THEN
    REWRITE_TAC[LENGTH] THENL [ARITH_TAC;ALL_TAC] THEN
    STRUCT_CASES_TAC (ISPEC `t:byte list` list_CASES) THEN
    REWRITE_TAC[LENGTH] THENL [ARITH_TAC;MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `6 <= LENGTH(MAP val (CONS (x:byte) (CONS y ys)))` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_MAP] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP (SPEC `tys:int64 list` HT_TYCON_LONG)
      (REWRITE_RULE[MAP] th);MAP]) THEN
  SUBGOAL_THEN `ht_input s1 (word_add a (word 1)) (CONS (y:byte) ys)`
    (fun th -> ASSUME_TAC(REWRITE_RULE[ht_input] th) THEN
               STRIP_ASSUME_TAC(REWRITE_RULE[HT_INPUT_CONS;ht_input] th)) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH(CONS (x:byte) (CONS y ys)))) s1 =
               CONS x (CONS y ys)` THEN
    REWRITE_TAC[GSYM ht_input;HT_INPUT_CONS] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes8 a) s1 = (x:byte)` ASSUME_TAC THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH(CONS (x:byte) (CONS y ys)))) s1 =
               CONS x (CONS y ys)` THEN
    REWRITE_TAC[GSYM ht_input;HT_INPUT_CONS] THEN MESON_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_TYCON_EXEC [2;3;4] THEN
  RULE_ASSUM_TAC (SIMP_RULE[VAL_WORD_SUB_EQ_0;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;
                            ARITH;WORD_REDUCE_CONV `val(word 50:int64)`]) THEN
  ASM_CASES_TAC `val(x:byte) = 50` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC;X86_STEPS_TAC HT_TYCON_EXEC [5;6;7] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_key_word]] THEN
  X86_STEPS_TAC HT_TYCON_EXEC [5;6] THEN
  SUBGOAL_THEN `read (memory :> bytes8 (word_add tbl (word(val(y:byte))))) s6 =
                  word(ht_class (val y))` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN MP_TAC(ISPEC `y:byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC;ALL_TAC] THEN
  X86_VSTEPS_TAC HT_TYCON_EXEC [7] THEN
  SUBGOAL_THEN `read R9 s7 = word(ht_class(val(y:byte)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES;WORD_VAL;HT_CLASS] THEN
    ASM_REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_8;ht_class] THEN
    MP_TAC(SPEC `val(y:byte)` HT_DIGIT) THEN CONV_TAC NUM_REDUCE_CONV THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[MOD_LT;ARITH_RULE `n < 32 ==> n < 256`] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s7" THEN
  X86_STEPS_TAC HT_TYCON_EXEC [8] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_CLASS]) THEN
  ASM_CASES_TAC `ht_digit (val(y:byte))` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_TYCON_EXEC [9;10;11] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_key_word];ALL_TAC] THEN
  X86_STEPS_TAC HT_TYCON_EXEC (9--12) THEN
  RULE_ASSUM_TAC (SIMP_RULE[VAL_WORD_SUB_EQ_0;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;
                            ARITH;WORD_REDUCE_CONV `val(word 32:int64)`]) THEN
  SUBGOAL_THEN
   `!l:byte list. word_sub (word(LENGTH(CONS x l))) (word 1):int64 = word(LENGTH l)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[LENGTH;ADD1] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(CONS (y:byte) ys) < 2 EXP 64 - 1 /\ LENGTH ys < 2 EXP 64 - 1`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH(CONS (x:byte) (CONS y ys)) < 18446744073709551615` THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stack (word 72):int64,72)
      (word_add a (word 1):int64,LENGTH(CONS (y:byte) ys)) /\
    nonoverlapping (word_sub stack (word 72):int64,72)
      (word_add a (word 2):int64,LENGTH(ys:byte list))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `nonoverlapping (word_sub stack (word 72):int64,72)
       (a:int64,LENGTH(CONS (x:byte) (CONS y ys)))` THEN
    REWRITE_TAC[LENGTH;ADD1] THEN DISCH_TAC THEN CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(tys:int64 list) <= 2 EXP 61` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `val(y:byte) = 32` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THENL
   [X86_STEPS_TAC HT_TYCON_EXEC (13--16) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_add (word_add a (word 1)) (word 1):int64 = word_add a (word 2)`;
     prove(`word_sub (word(LENGTH(CONS (y:byte) ys))) (word 1):int64 = word(LENGTH ys)`,
           REWRITE_TAC[LENGTH;ADD1] THEN CONV_TAC WORD_RULE)]) THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_tycon_mc,HT_TYCON_EXEC,104,ht_fun_mc,
      REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_FUN_SUBROUTINE)
     [`ys:byte list`;`word_add a (word 2):int64`;`tbl:int64`;`tys:int64 list`;`base:int64`;
      `pc + 104`;`stack:int64`;`ra:int64`] 17;
    X86_STEPS_TAC HT_TYCON_EXEC [13] THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_tycon_mc,HT_TYCON_EXEC,104,ht_fun_mc,
      REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_FUN_SUBROUTINE)
     [`CONS (y:byte) ys`;`word_add a (word 1):int64`;`tbl:int64`;`tys:int64 list`;`base:int64`;
      `pc + 104`;`stack:int64`;`ra:int64`] 14] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MAP]);;
