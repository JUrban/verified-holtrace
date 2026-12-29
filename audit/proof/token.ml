(* Exact short keyword comparison, including the length and any zero bytes. *)
needs "../../proof/walk.ml";;

let ht_token_mc = define_assert_from_elf "ht_token_mc" "../token.o"
 [0xb8;0x01;0x00;0x00;0x00;0x48;0x83;0xfe;0x07;0x77;0x17;0x48;
  0x85;0xf6;0x74;0x14;0x0f;0xb6;0x0f;0x48;0xc1;0xe0;0x08;0x48;
  0x01;0xc8;0x48;0xff;0xc7;0x48;0xff;0xce;0xeb;0xe9;0x31;0xc0;0xc3];;

let HT_TOKEN_EXEC = X86_MK_EXEC_RULE ht_token_mc;;

let ht_token_acc = new_recursive_definition list_RECURSION
 `(ht_token_acc [] a = a) /\
  (ht_token_acc (CONS (b:byte) bs) a = ht_token_acc bs (256*a+val b))`;;

let ht_token_rev = new_recursive_definition list_RECURSION
 `(ht_token_rev [] = 1) /\
  (ht_token_rev (CONS (b:byte) bs) = 256 * ht_token_rev bs + val b)`;;

let ht_token_word = new_definition
 `ht_token_word bs:int64 =
     if LENGTH bs <= 7 then word (ht_token_acc bs 1) else word 0`;;

let HT_TOKEN_FOLD = prove
 (`!xs ys. ht_token_acc xs (ht_token_rev ys) = ht_token_rev (APPEND (REVERSE xs) ys)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[REVERSE;APPEND;ht_token_acc;GSYM APPEND_ASSOC] THEN
  GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `CONS (h:byte) ys`) THEN REWRITE_TAC[ht_token_rev]);;

let HT_TOKEN_REV = prove
 (`!bs. ht_token_acc bs 1 = ht_token_rev (REVERSE bs)`,
  GEN_TAC THEN MP_TAC(SPECL [`bs:byte list`;`[]:byte list`] HT_TOKEN_FOLD) THEN
  REWRITE_TAC[APPEND_NIL;ht_token_rev]);;

let HT_TOKEN_LIMIT = prove
 (`!bs. 0 < ht_token_rev bs /\ ht_token_rev bs < 2 * 256 EXP LENGTH bs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_token_rev;LENGTH;EXP] THENL
   [ARITH_TAC;MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ASM_ARITH_TAC]);;

let HT_TOKEN_RANGE = prove
 (`!bs. LENGTH bs <= 7 ==> 0 < ht_token_acc bs 1 /\ ht_token_acc bs 1 < 2 EXP 64`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `REVERSE(bs:byte list)` HT_TOKEN_LIMIT) THEN
  REWRITE_TAC[LENGTH_REVERSE;HT_TOKEN_REV] THEN
  SUBGOAL_THEN `256 EXP LENGTH(bs:byte list) <= 256 EXP 7` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;ASM_ARITH_TAC]);;

let HT_TOKEN_INJ = prove
 (`!xs ys. ht_token_rev xs = ht_token_rev ys ==> xs = ys`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ys:byte list` list_CASES) THEN
  REWRITE_TAC[ht_token_rev;NOT_CONS_NIL;CONS_11] THENL
   [MP_TAC(SPEC `t:byte list` HT_TOKEN_LIMIT) THEN ARITH_TAC;
    MP_TAC(SPEC `t:byte list` HT_TOKEN_LIMIT) THEN ARITH_TAC;
    MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN MP_TAC(ISPEC `h':byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `ht_token_rev t = ht_token_rev t'` ASSUME_TAC THENL
     [ASM_CASES_TAC `ht_token_rev t = ht_token_rev t'` THEN ASM_ARITH_TAC;
      CONJ_TAC THENL [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC;ASM_MESON_TAC[]]]]);;

let HT_TOKEN_MATCH = prove
 (`!xs ys. LENGTH ys <= 7 ==> (ht_token_word xs = ht_token_word ys <=> xs = ys)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL [ALL_TAC;SIMP_TAC[]] THEN
  MP_TAC(SPEC `xs:byte list` HT_TOKEN_RANGE) THEN MP_TAC(SPEC `ys:byte list` HT_TOKEN_RANGE) THEN
  ASM_CASES_TAC `LENGTH(xs:byte list) <= 7` THEN
  ASM_REWRITE_TAC[ht_token_word;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  STRIP_TAC THEN TRY (DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_SIMP_TAC[MOD_LT;MOD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_MESON_TAC[LT_REFL;HT_TOKEN_REV;HT_TOKEN_INJ;REVERSE_REVERSE]);;

let HT_TOKEN_LOOP = prove
 (`!bs a acc pc.
    LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_token_mc /\
           read RIP s = word(pc + 11) /\ read RDI s = a /\
           read RSI s = word(LENGTH bs) /\ read RAX s = word acc /\ ht_input s a bs)
      (\s. read RIP s = word(pc + 36) /\ read RAX s = word(ht_token_acc bs acc))
      (MAYCHANGE [RIP;RAX;RDI;RSI;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;ht_token_acc] THEN DISCH_TAC THENL
   [X86_SIM_TAC HT_TOKEN_EXEC [1;2];ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 11`
    `\s. read RDI s = word_add a (word 1) /\ read RSI s = word(LENGTH t) /\
         read RAX s = word(256*acc+val(h:byte)) /\ ht_input s (word_add a (word 1)) t` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[HT_INPUT_CONS;ht_input] THEN ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC HT_TOKEN_EXEC [1] THEN
    SUBGOAL_THEN `~(val(word(SUC(LENGTH(t:byte list))):int64) = 0)`
      (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
     [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC];ALL_TAC] THEN
    X86_STEPS_TAC HT_TOKEN_EXEC (2--8) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`] THEN
    SUBGOAL_THEN `word_zx (word_zx h:int32):int64 = word_zx (h:byte)` SUBST1_TAC THENL
     [BITBLAST_TAC;REWRITE_TAC[word_zx;WORD_SHL_WORD;GSYM WORD_ADD] THEN
       AP_TERM_TAC THEN ARITH_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let HT_TOKEN_SUBROUTINE = prove
 (`!bs a pc stack ra.
    LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_token_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs)] s /\ ht_input s a bs)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = ht_token_word bs)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS;ht_input] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TOKEN_EXEC [1;2;3] THEN
  SUBGOAL_THEN
    `val(word(LENGTH(bs:byte list)):int64) < 7 \/
     val(word_sub (word(LENGTH bs)) (word 7):int64) = 0 <=>
     LENGTH bs <= 7`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(bs:byte list) <= 7` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_SUBROUTINE_SIM_TAC
     (ht_token_mc,HT_TOKEN_EXEC,0,ht_token_mc,REWRITE_RULE[ht_input] HT_TOKEN_LOOP)
     [`bs:byte list`;`a:int64`;`1`;`pc:num`] 4 THEN
    X86_STEPS_TAC HT_TOKEN_EXEC [5];
    X86_STEPS_TAC HT_TOKEN_EXEC [4;5]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_token_word]);;
