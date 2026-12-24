(* The shared operand decoder in the e/f payload. The end pointer z
   stays fixed in the specification while the remaining length falls. *)
needs "../../proof/fetch.ml";;

let ht_operand_mc = define_assert_from_elf "ht_operand_mc" "../operand.o"
 [0x48;0x85;0xf6;0x74;0x21;0x44;0x0f;0xb6;0x17;0x42;0x0f;0xb6;0x84;0x12;
  0x00;0x01;0x00;0x00;0x85;0xc0;0x74;0x16;0x48;0x29;0xc1;0x72;0x0b;0x48;
  0xff;0xc7;0x48;0xff;0xce;0x49;0x8b;0x04;0xc8;0xc3;0x31;0xc0;0x83;0xe8;
  0x01;0xc3;0x41;0x83;0xfa;0x2d;0x74;0x0c;0x42;0x0f;0xb6;0x04;0x12;0x83;
  0xf8;0x20;0x73;0xea;0xeb;0x1a;0x48;0xff;0xce;0x74;0xe3;0x48;0xff;0xc7;
  0x44;0x0f;0xb6;0x1f;0x42;0x0f;0xb6;0x04;0x1a;0x85;0xc0;0x74;0xd3;0x83;
  0xf8;0x20;0x73;0xce;0x48;0xff;0xc7;0x48;0xff;0xce;0x74;0x43;0x44;0x0f;
  0xb6;0x1f;0x46;0x0f;0xb6;0x1c;0x1a;0x41;0x83;0xfb;0x20;0x73;0x29;0x85;
  0xc0;0x74;0xb3;0x48;0xc1;0xe0;0x05;0x4c;0x01;0xd8;0x48;0xff;0xc7;0x48;
  0xff;0xce;0x74;0x21;0x44;0x0f;0xb6;0x1f;0x46;0x0f;0xb6;0x1c;0x1a;0x41;
  0x83;0xfb;0x20;0x73;0x07;0x4c;0x39;0xc8;0x72;0xdd;0xeb;0x8e;0x80;0x3f;
  0x20;0x75;0x06;0x48;0xff;0xc7;0x48;0xff;0xce;0x41;0x83;0xfa;0x2d;0x74;
  0x11;0x48;0x39;0xc8;0x0f;0x83;0x74;0xff;0xff;0xff;0x49;0x8b;0x04;0xc0;
  0x48;0x85;0xc0;0xc3;0x48;0x29;0xc1;0x0f;0x82;0x63;0xff;0xff;0xff;0x49;
  0x8b;0x04;0xc8;0xc3];;

let HT_OPERAND_EXEC = X86_MK_EXEC_RULE ht_operand_mc;;

let ht_op_found = new_recursive_definition option_RECURSION
 `(ht_op_found z xs NONE s <=> read CF s) /\
  (ht_op_found z xs (SOME(p:num#num list)) s <=>
    ~read CF s /\ read RAX s = EL (FST p) xs /\
    read RDI s = word_sub z (word(LENGTH(SND p))) /\ read RSI s = word(LENGTH(SND p)))`;;

let ht_op_return = new_definition
 `ht_op_return z xs stk ra result s <=>
    read RIP s = ra /\ read RSP s = word_add stk (word 8) /\
    ht_op_found z xs result s`;;

let ht_op_regs = new_definition
 `ht_op_regs pc stk ra base xs tag s <=>
    bytes_loaded s (word pc) ht_operand_mc /\
    read RSP s = stk /\ read (memory :> bytes64 stk) s = ra /\
    read R8 s = base /\ read RCX s = word(LENGTH xs) /\ ht_arena base xs s /\
    read R10 s = word tag`;;

let ht_operand_changes = new_definition
 `ht_operand_changes = (MAYCHANGE [RIP;RSP;RAX;RCX;RDI;RSI;R10;R11] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_op_done =
 `!pc stk ra base xs z tag m ys.
    LENGTH xs < 2 EXP 64 /\ tag < 256 /\ m < 2 EXP 64 /\ (tag = 45 ==> ~(m = 0))
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_operand_mc /\ read RIP s = word(pc + 163) /\
          ht_op_regs pc stk ra base xs tag s /\
          read RDI s = word_sub z (word(LENGTH ys)) /\ read RSI s = word(LENGTH ys) /\
          read RAX s = word m)
     (ht_op_return z xs stk ra (ht_adjust (LENGTH xs) (tag = 45) (SOME(m,ys))))
     ht_operand_changes`;;

let HT_OPERAND_SPLIT tm =
  ASM_CASES_TAC tm THEN FIRST_X_ASSUM (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th THEN REWRITE_TAC[th]);;

let HT_OPERAND_DONE = prove
 (ht_op_done,
  REWRITE_TAC[ht_op_regs;ht_operand_changes;SOME_FLAGS;ht_adjust;FST;SND;ht_arena] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OPERAND_EXEC (1--2) THEN
  SUBGOAL_THEN `val(word_sub (word_zx(word tag:int64):int32) (word 45)) = 0 <=> tag = 45` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD_SUB_EQ_0;GSYM VAL_EQ;WORD_ZX_WORD;DIMINDEX_64;DIMINDEX_32;VAL_WORD;ARITH] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 256 ==> n < 4294967296 /\ n < 18446744073709551616`] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  HT_OPERAND_SPLIT `tag = 45` THEN X86_STEPS_TAC HT_OPERAND_EXEC [3;4] THEN
  HT_VAL_TAC [`m:num`;`LENGTH(xs:int64 list)`] THENL
   [HT_OPERAND_SPLIT `LENGTH(xs:int64 list) < m` THENL
     [X86_STEPS_TAC HT_OPERAND_EXEC (5--7) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[ht_op_return;ht_op_found];
      X86_VSTEPS_TAC HT_OPERAND_EXEC [5] THEN
      SUBGOAL_THEN `read RAX s5 = EL (m-1) (xs:int64 list)` ASSUME_TAC THENL
       [SUBGOAL_THEN `val(word_sub (word(LENGTH(xs:int64 list))) (word m):int64) =
          LENGTH xs - 1 - (m-1)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[VAL_WORD_SUB_CASES;VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC;
          ASM_SIMP_TAC[ARITH_RULE `~(m=0) /\ ~(n < m) ==> m - 1 < n`]];
        ALL_TAC] THEN
      DISCARD_OLDSTATE_TAC "s5" THEN X86_STEPS_TAC HT_OPERAND_EXEC [6] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_op_return;ht_op_found;FST;SND]];
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM NOT_LT]) THEN
    HT_OPERAND_SPLIT `m < LENGTH(xs:int64 list)` THENL
     [X86_VSTEPS_TAC HT_OPERAND_EXEC [5] THEN
      SUBGOAL_THEN `read RAX s5 = EL (LENGTH xs-1-m) (xs:int64 list)` ASSUME_TAC THENL
       [SUBGOAL_THEN `LENGTH(xs:int64 list)-1-(LENGTH xs-1-m) = m /\
                     LENGTH xs-1-m < LENGTH xs` STRIP_ASSUME_TAC THENL
         [ASM_ARITH_TAC;ALL_TAC] THEN
        FIRST_X_ASSUM (fun th -> if free_in `s4:x86state` (concl th) then
          MP_TAC (SPEC `LENGTH(xs:int64 list)-1-m` th) else failwith "load") THEN
        ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];
        ALL_TAC] THEN
      DISCARD_OLDSTATE_TAC "s5" THEN X86_STEPS_TAC HT_OPERAND_EXEC [6;7];
      X86_STEPS_TAC HT_OPERAND_EXEC (5--7)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_op_return;ht_op_found;FST;SND]]);;

let HT_OPERAND_ADVANCE = WORD_RULE
 `word_add (word_sub z (word(SUC n))) (word 1):int64 = word_sub z (word n)`;;

let ht_op_space =
 `!pc stk ra base xs z tag m h t.
    LENGTH xs < 2 EXP 64 /\ tag < 256 /\ m < 2 EXP 64 /\ (tag = 45 ==> ~(m = 0))
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_operand_mc /\ read RIP s = word(pc + 152) /\
          ht_op_regs pc stk ra base xs tag s /\
          read RDI s = word_sub z (word(SUC(LENGTH(t:byte list)))) /\ read RSI s = word(SUC(LENGTH t)) /\
          read (memory :> bytes8 (word_sub z (word(SUC(LENGTH t))))) s = h /\
          read RAX s = word m)
     (ht_op_return z xs stk ra (ht_adjust (LENGTH xs) (tag = 45)
       (SOME(m,ht_skip (MAP val (CONS h (t:byte list)))))))
     ht_operand_changes`;;

let HT_OPERAND_SPACE = prove
 (ht_op_space,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ys = ht_skip(MAP val (CONS h (t:byte list)))` THEN
  REWRITE_TAC[ht_operand_changes;SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 163`
   `\s. ht_op_regs pc stk ra base xs tag s /\
        read RDI s = word_sub z (word(LENGTH(ys:num list))) /\
        read RSI s = word(LENGTH ys) /\ read RAX s = word m` THEN CONJ_TAC THENL
   [EXPAND_TAC "ys" THEN REWRITE_TAC[ht_op_regs;ht_arena;ht_skip;MAP;HD;TL;NOT_CONS_NIL] THEN
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OPERAND_EXEC [1;2] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[prove
     (`!c:byte. val(word_sub c (word 32)) = 0 <=> val c = 32`,
      REWRITE_TAC[VAL_WORD_SUB_EQ_0;GSYM VAL_EQ;VAL_WORD;DIMINDEX_8;ARITH] THEN CONV_TAC NUM_REDUCE_CONV)]) THEN
    HT_OPERAND_SPLIT `val(h:byte) = 32` THENL
     [X86_STEPS_TAC HT_OPERAND_EXEC [3;4];ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LENGTH;LENGTH_MAP;HT_OPERAND_ADVANCE;ADD1;WORD_SUB_ADD];
    REWRITE_TAC[ht_op_regs;GSYM CONJ_ASSOC] THEN
    MATCH_MP_TAC (REWRITE_RULE[ht_op_regs;ht_operand_changes;SOME_FLAGS;GSYM CONJ_ASSOC] HT_OPERAND_DONE) THEN
    ASM_REWRITE_TAC[]]);;

(* When the first digit was zero it must be the only digit. The code
   checks before shifting that the new accumulator fits in 64 bits. *)
let ht_op_tail = new_definition
 `ht_op_tail first a xs =
    let m,ys = ht_scan xs a in
    if m < 2 EXP 64 /\ (first /\ a = 0 ==> LENGTH ys = LENGTH xs)
    then SOME(m,ht_skip ys) else NONE`;;

let HT_OPERAND_DIGIT = prove
 (`!first a c xs. ht_digit c ==>
    ht_op_tail first a (CONS c xs) =
      if (first /\ a = 0) \/ 2 EXP 59 <= a then NONE
      else ht_op_tail F (32*a+ht_value c) xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ht_op_tail;ht_scan] THEN
  MP_TAC(SPECL [`xs:num list`;`32*a + ht_value c`] HT_SCAN) THEN
  STRUCT_CASES_TAC (ISPEC `ht_scan xs (32*a + ht_value c)` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;FST;SND;LENGTH] THEN
  STRIP_TAC THEN BOOL_CASES_TAC `first:bool` THEN REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_OPERAND_STOP = prove
 (`!first a c xs. ~ht_digit c /\ a < 2 EXP 64 ==>
    ht_op_tail first a (CONS c xs) = SOME(a,ht_skip(CONS c xs))`,
  SIMP_TAC[ht_op_tail;ht_scan;LET_DEF;LET_END_DEF]);;

let HT_OPERAND_SHIFT = prove
 (`!a d. a < 2 EXP 59 /\ d < 32 ==>
    32*a + d < 2 EXP 64 /\
    word_add (word_shl (word a) 5) (word d):int64 = word(32*a + d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_ARITH_TAC;REWRITE_TAC[word_shl;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a < 2 EXP 59 ==> a < 2 EXP 64`;
       GSYM WORD_ADD;MULT_SYM;ARITH]]);;

let ht_op_scan_spec =
 `!bs first pc stk ra base xs z tag m tbl.
    SUC(LENGTH bs) < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 /\ tag < 256 /\
    m < 2 EXP 64 /\ (first ==> m < 32) /\ (tag = 45 ==> ~(m = 0))
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_operand_mc /\
          read RIP s = word(pc + (if first then 88 else 122)) /\
          ht_op_regs pc stk ra base xs tag s /\
          read RDI s = word_sub z (word(SUC(LENGTH bs))) /\ read RSI s = word(SUC(LENGTH bs)) /\
          read RAX s = word m /\ read R9 s = word(2 EXP 59) /\
          read RDX s = tbl /\ ht_digits tbl s /\
          ht_input s (word_sub z (word(LENGTH bs))) bs)
     (ht_op_return z xs stk ra (ht_adjust (LENGTH xs) (tag = 45)
       (ht_op_tail first m (MAP val bs))))
     ht_operand_changes`;;

let HT_OPERAND_ZX = prove
 (`!c:byte. word_zx(word_zx c:int32):int64 = word_zx c`, BITBLAST_TAC);;

let HT_OPERAND_CLASS = prove
 (`!c. (&(val(word_zx(word(ht_class c):int64):int32)):int) - &32 =
        &(val(word_sub (word_zx(word(ht_class c):int64):int32) (word 32))) <=> ~ht_digit c`,
  GEN_TAC THEN MP_TAC(SPEC `c:num` HT_DIGIT) THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES;WORD_ZX_WORD;VAL_WORD;DIMINDEX_32;DIMINDEX_64;ht_class] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 32 ==> n < 4294967296 /\ n < 18446744073709551616`] THEN
    ASM_REWRITE_TAC[GSYM NOT_LT;GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

let HT_OPERAND_FETCH_TAC =
  REWRITE_TAC[ht_op_regs;ht_arena;ht_digits;HT_INPUT_CONS;ht_input] THEN
  HT_OPERAND_SPLIT `first:bool` THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OPERAND_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_OPERAND_ADVANCE;
     WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`]) THEN
  (SUBGOAL_THEN `~(val(word(SUC(LENGTH(t:byte list))):int64) = 0)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    SUBGOAL_THEN `SUC(LENGTH(t:byte list)) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT;NOT_SUC]];
    ALL_TAC]) THEN
  X86_STEPS_TAC HT_OPERAND_EXEC [3;4] THEN X86_VSTEPS_TAC HT_OPERAND_EXEC [5] THEN
  (SUBGOAL_THEN `read R11 s5 = word(ht_class(val(h:byte)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HT_OPERAND_ZX;MULT_CLAUSES;WORD_VAL;HT_CLASS];ALL_TAC]) THEN
  DISCARD_OLDSTATE_TAC "s5" THEN X86_STEPS_TAC HT_OPERAND_EXEC [6;7] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HT_OPERAND_CLASS]) THEN
  HT_BRANCH_TAC `ht_digit(val(h:byte))`;;

let HT_OPERAND_SCAN = prove
 (ht_op_scan_spec,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAP;LENGTH;ht_operand_changes;SOME_FLAGS] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[ht_op_tail;ht_scan;LET_DEF;LET_END_DEF;ht_skip] THEN
    ENSURES_SEQUENCE_TAC `pc + 163`
      `\s. ht_op_regs pc stk ra base xs tag s /\
           read RDI s = word_sub z (word 0) /\ read RSI s = word 0 /\ read RAX s = word m` THEN CONJ_TAC THENL
     [BOOL_CASES_TAC `first:bool` THEN REWRITE_TAC[ht_op_regs;ht_arena;ht_input;ADD1] THEN
      X86_SIM_TAC HT_OPERAND_EXEC (1--3) THEN CONV_TAC WORD_RULE;
      MP_TAC(SPECL [`pc:num`;`stk:int64`;`ra:int64`;`base:int64`;`xs:int64 list`;`z:int64`;
         `tag:num`;`m:num`;`[]:num list`] HT_OPERAND_DONE) THEN
      ASM_REWRITE_TAC[LENGTH;ht_operand_changes;SOME_FLAGS]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ht_digit(val(h:byte))` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[HT_OPERAND_STOP] THEN
    ENSURES_SEQUENCE_TAC `pc + 152`
     `\s. ht_op_regs pc stk ra base xs tag s /\
          read RDI s = word_sub z (word(SUC(LENGTH(t:byte list)))) /\ read RSI s = word(SUC(LENGTH t)) /\
          read (memory :> bytes8 (word_sub z (word(SUC(LENGTH t))))) s = h /\
          read RAX s = word m` THEN CONJ_TAC THENL
     [HT_OPERAND_FETCH_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`pc:num`;`stk:int64`;`ra:int64`;`base:int64`;`xs:int64 list`;`z:int64`;
         `tag:num`;`m:num`;`h:byte`;`t:byte list`] HT_OPERAND_SPACE) THEN
      ASM_REWRITE_TAC[MAP;ht_operand_changes;SOME_FLAGS]]] THEN
  ASM_SIMP_TAC[HT_OPERAND_DIGIT] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_DIGIT) THEN
  ASM_CASES_TAC `first /\ m=0 \/ 2 EXP 59 <= m` THENL
   [HT_OPERAND_FETCH_TAC THEN X86_STEPS_TAC HT_OPERAND_EXEC [8;9] THENL
     [SUBGOAL_THEN `m = 0` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th;WORD_ZX_0;VAL_WORD_0])) THENL
       [ASM_ARITH_TAC;ALL_TAC] THEN X86_STEPS_TAC HT_OPERAND_EXEC (10--12) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_op_return;ht_adjust;ht_op_found];
      SUBGOAL_THEN `~(val(word m:int64) < 576460752303423488)`
       (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
       [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC;ALL_TAC] THEN
      X86_STEPS_TAC HT_OPERAND_EXEC (10--13) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_op_return;ht_adjust;ht_op_found]];
    ALL_TAC] THEN
  SUBGOAL_THEN `m < 2 EXP 59 /\ (first ==> ~(m=0))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NOT_LE];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC (MATCH_MP HT_OPERAND_SHIFT (CONJ th h)))) THEN
  ENSURES_SEQUENCE_TAC `pc + 122`
   `\s. ht_op_regs pc stk ra base xs tag s /\
        read RDI s = word_sub z (word(SUC(LENGTH(t:byte list)))) /\
        read RSI s = word(SUC(LENGTH t)) /\
        read RAX s = word(32*m + ht_value(val(h:byte))) /\ read R9 s = word(2 EXP 59) /\
        read RDX s = tbl /\ ht_digits tbl s /\
        ht_input s (word_sub z (word(LENGTH t))) t` THEN CONJ_TAC THENL
   [HT_OPERAND_FETCH_TAC THEN X86_STEPS_TAC HT_OPERAND_EXEC [8;9] THENL
     [SUBGOAL_THEN `~(val(word_zx(word m:int64):int32) = 0)`
       (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
       [SUBGOAL_THEN `m < 2 EXP 32` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
        ASM_SIMP_TAC[WORD_ZX_WORD;VAL_WORD;DIMINDEX_64;DIMINDEX_32;MOD_LT];
        ALL_TAC];
      SUBGOAL_THEN `val(word m:int64) < 576460752303423488`
       (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
       [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC;ALL_TAC]] THEN
    X86_STEPS_TAC HT_OPERAND_EXEC [10;11] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_class;HT_OPERAND_ADVANCE];
    FIRST_ASSUM (MP_TAC o SPECL [`F`;`pc:num`;`stk:int64`;`ra:int64`;`base:int64`;
       `xs:int64 list`;`z:int64`;`tag:num`;`32*m + ht_value(val(h:byte))`;`tbl:int64`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[ht_operand_changes;SOME_FLAGS]]]);;

let HT_OPERAND_ZERO = prove
 (`!c. ht_digit c ==> (ht_value c = 0 <=> c = 48)`,
  REWRITE_TAC[ht_digit;ht_value] THEN ARITH_TAC);;

let HT_OPERAND_MAG = prove
 (`!c xs. ht_read_mag (CONS c xs) =
    if ht_digit c then ht_op_tail T (ht_value c) xs else NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_read_mag;NOT_CONS_NIL;HD;TL;ht_scan;ht_op_tail] THEN
  ASM_CASES_TAC `ht_digit c` THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;LENGTH;LT_REFL;
    MULT_CLAUSES;ADD_CLAUSES] THEN
  MP_TAC(SPECL [`xs:num list`;`ht_value c`] HT_SCAN) THEN
  STRUCT_CASES_TAC (ISPEC `ht_scan xs (ht_value c)` PAIR_SURJECTIVE) THEN
  ASM_SIMP_TAC[LET_DEF;LET_END_DEF;HT_OPERAND_ZERO;LT_SUC_LE]);;

let HT_OPERAND_NEG_ZERO = prove
 (`!n c xs. ht_digit c /\ ht_value c = 0 ==>
    ht_adjust n T (ht_read_mag (CONS c xs)) = NONE`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HT_OPERAND_MAG;ht_op_tail;ht_scan;LET_DEF;LET_END_DEF;ht_adjust;FST] THEN
  ASM_CASES_TAC `ht_digit h` THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ht_adjust;FST;ARITH;ADD_CLAUSES;MULT_CLAUSES] THEN
  MP_TAC(SPECL [`t:num list`;`ht_value h`] HT_SCAN) THEN
  STRUCT_CASES_TAC (ISPEC `ht_scan t (ht_value h)` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[FST;SND;LENGTH;MULT_CLAUSES;ADD_CLAUSES;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_adjust] THEN ASM_ARITH_TAC);;

let ht_operand_neg =
 `!bs pc stk ra base xs z tbl.
    SUC(LENGTH bs) < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_operand_mc /\ read RIP s = word(pc + 62) /\
          ht_op_regs pc stk ra base xs 45 s /\
          read RDI s = word_sub z (word(SUC(LENGTH bs))) /\ read RSI s = word(SUC(LENGTH bs)) /\
          read R9 s = word(2 EXP 59) /\ read RDX s = tbl /\ ht_digits tbl s /\
          ht_input s (word_sub z (word(LENGTH bs))) bs)
     (ht_op_return z xs stk ra (ht_adjust (LENGTH xs) T (ht_read_mag(MAP val bs))))
     ht_operand_changes`;;

let HT_OPERAND_CLASS_ZERO = prove
 (`!c. val(word_zx(word(ht_class c):int64):int32) = 0 <=>
        ht_digit c /\ ht_value c = 0`,
  GEN_TAC THEN MP_TAC(SPEC `c:num` HT_DIGIT) THEN
  REWRITE_TAC[WORD_ZX_WORD;VAL_WORD;DIMINDEX_32;DIMINDEX_64;ht_class] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 32 ==> n < 2 EXP 32 /\ n < 2 EXP 64`];
    CONV_TAC NUM_REDUCE_CONV]);;

let HT_OPERAND_NEG_LOAD_TAC =
  REWRITE_TAC[ht_op_regs;ht_arena;ht_digits;HT_INPUT_CONS;ht_input] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OPERAND_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`]) THEN
  SUBGOAL_THEN `~(val(word(SUC(LENGTH(t:byte list))):int64) = 0)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    SUBGOAL_THEN `SUC(LENGTH(t:byte list)) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT;NOT_SUC]];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_OPERAND_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_OPERAND_ADVANCE]) THEN
  X86_STEPS_TAC HT_OPERAND_EXEC [4] THEN X86_VSTEPS_TAC HT_OPERAND_EXEC [5] THEN
  SUBGOAL_THEN `read RAX s5 = word(ht_class(val(h:byte)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HT_OPERAND_ZX;MULT_CLAUSES;WORD_VAL;HT_CLASS];ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s5" THEN X86_STEPS_TAC HT_OPERAND_EXEC [6;7] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HT_OPERAND_CLASS_ZERO]);;

let HT_OPERAND_NEG = prove
 (ht_operand_neg,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_operand_changes;SOME_FLAGS;LENGTH;MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[ht_op_regs;ht_arena;ht_digits;ht_input;ht_read_mag;ht_adjust] THEN
    X86_SIM_TAC HT_OPERAND_EXEC (1--5) THEN ASM_REWRITE_TAC[ht_op_return;ht_op_found];ALL_TAC] THEN
  ASM_CASES_TAC `ht_digit(val(h:byte))` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[HT_OPERAND_MAG;ht_adjust] THEN HT_OPERAND_NEG_LOAD_TAC THEN
    HT_BRANCH_TAC `ht_digit(val(h:byte))` THEN X86_STEPS_TAC HT_OPERAND_EXEC [8;9] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HT_OPERAND_CLASS]) THEN HT_BRANCH_TAC `ht_digit(val(h:byte))` THEN
    X86_STEPS_TAC HT_OPERAND_EXEC (10--12) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_op_return;ht_op_found]] THEN
  ASM_CASES_TAC `ht_value(val(h:byte)) = 0` THENL
   [ASM_SIMP_TAC[HT_OPERAND_NEG_ZERO] THEN HT_OPERAND_NEG_LOAD_TAC THEN
    HT_BRANCH_TAC `ht_digit(val(h:byte))` THEN HT_BRANCH_TAC `ht_value(val(h:byte)) = 0` THEN
    X86_STEPS_TAC HT_OPERAND_EXEC (8--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_op_return;ht_op_found];ALL_TAC] THEN
  ASM_REWRITE_TAC[HT_OPERAND_MAG] THEN
  ENSURES_SEQUENCE_TAC `pc + 88`
   `\s. ht_op_regs pc stk ra base xs 45 s /\
        read RDI s = word_sub z (word(SUC(LENGTH(t:byte list)))) /\
        read RSI s = word(SUC(LENGTH t)) /\ read RAX s = word(ht_value(val(h:byte))) /\
        read R9 s = word(2 EXP 59) /\ read RDX s = tbl /\ ht_digits tbl s /\
        ht_input s (word_sub z (word(LENGTH t))) t` THEN CONJ_TAC THENL
   [HT_OPERAND_NEG_LOAD_TAC THEN
    HT_BRANCH_TAC `ht_digit(val(h:byte))` THEN HT_BRANCH_TAC `~(ht_value(val(h:byte)) = 0)` THEN
    X86_STEPS_TAC HT_OPERAND_EXEC [8;9] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HT_OPERAND_CLASS]) THEN HT_BRANCH_TAC `ht_digit(val(h:byte))` THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_class;HT_OPERAND_ADVANCE];
    MP_TAC(SPECL [`t:byte list`;`T`;`pc:num`;`stk:int64`;`ra:int64`;`base:int64`;
       `xs:int64 list`;`z:int64`;`45`;`ht_value(val(h:byte))`;`tbl:int64`] HT_OPERAND_SCAN) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_DIGIT) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[ht_operand_changes;SOME_FLAGS]]]);;

let ht_operand_number =
 `!h t pc stk ra base xs z tbl.
    SUC(LENGTH t) < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_operand_mc /\ read RIP s = word(pc + 44) /\
          ht_op_regs pc stk ra base xs (val h) s /\
          read RDI s = word_sub z (word(SUC(LENGTH t))) /\ read RSI s = word(SUC(LENGTH t)) /\
          read R9 s = word(2 EXP 59) /\ read RDX s = tbl /\ ht_digits tbl s /\
          ht_input s (word_sub z (word(LENGTH t))) (t:byte list))
     (ht_op_return z xs stk ra (ht_adjust (LENGTH xs) (val(h:byte) = 45)
       (ht_read_mag (if val h = 45 then MAP val t else CONS (val h) (MAP val t)))))
     ht_operand_changes`;;

let HT_OPERAND_DASH = prove
 (`!h:byte. val(word_sub (word_zx(word (val h):int64):int32) (word 45)) = 0 <=>
     val h = 45`,
  GEN_TAC THEN MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  REWRITE_TAC[VAL_WORD_SUB_EQ_0;GSYM VAL_EQ;WORD_ZX_WORD;DIMINDEX_64;DIMINDEX_32;VAL_WORD] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 8 ==> n < 2 EXP 32 /\ n < 2 EXP 64`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HT_OPERAND_SIGN_TAC =
  REWRITE_TAC[ht_op_regs;ht_arena;HT_DIGITS_BOUND;ht_input] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OPERAND_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_OPERAND_DASH]) THEN HT_BRANCH_TAC `val(h:byte) = 45`;;

let HT_OPERAND_POS_TAC =
  HT_OPERAND_SIGN_TAC THEN X86_VSTEPS_TAC HT_OPERAND_EXEC [3] THEN
  SUBGOAL_THEN `read RAX s3 = word(ht_class(val(h:byte)))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[HT_OPERAND_ZX;MULT_CLAUSES;WORD_VAL;HT_CLASS];
    ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s3" THEN X86_STEPS_TAC HT_OPERAND_EXEC [4;5] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_OPERAND_CLASS]) THEN HT_BRANCH_TAC `ht_digit(val(h:byte))`;;

let HT_OPERAND_NUMBER = prove
 (ht_operand_number,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_operand_changes;SOME_FLAGS] THEN
  ASM_CASES_TAC `val(h:byte) = 45` THENL
   [REWRITE_TAC[ASSUME `val(h:byte) = 45`] THEN
    ENSURES_SEQUENCE_TAC `pc + 62`
     `\s. ht_op_regs pc stk ra base xs 45 s /\
          read RDI s = word_sub z (word(SUC(LENGTH(t:byte list)))) /\ read RSI s = word(SUC(LENGTH t)) /\
          read R9 s = word(2 EXP 59) /\ read RDX s = tbl /\ ht_digits tbl s /\
          ht_input s (word_sub z (word(LENGTH t))) t` THEN CONJ_TAC THENL
     [REWRITE_TAC[ht_op_regs;ht_arena;ht_digits;ht_input] THEN X86_SIM_TAC HT_OPERAND_EXEC [1;2];
      MATCH_MP_TAC (REWRITE_RULE[ht_operand_changes;SOME_FLAGS] HT_OPERAND_NEG) THEN
      ASM_REWRITE_TAC[]];ALL_TAC] THEN
  ASM_CASES_TAC `ht_digit(val(h:byte))` THEN ASM_REWRITE_TAC[HT_OPERAND_MAG] THENL
   [ALL_TAC;HT_OPERAND_POS_TAC THEN X86_STEPS_TAC HT_OPERAND_EXEC (6--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_op_return;ht_adjust;ht_op_found]] THEN
  ENSURES_SEQUENCE_TAC `pc + 88`
   `\s. ht_op_regs pc stk ra base xs (val(h:byte)) s /\
        read RDI s = word_sub z (word(SUC(LENGTH(t:byte list)))) /\
        read RSI s = word(SUC(LENGTH t)) /\ read RAX s = word(ht_value(val h)) /\
        read R9 s = word(2 EXP 59) /\ read RDX s = tbl /\ ht_digits tbl s /\
        ht_input s (word_sub z (word(LENGTH t))) t` THEN CONJ_TAC THENL
   [HT_OPERAND_POS_TAC THEN X86_STEPS_TAC HT_OPERAND_EXEC [6] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_class];
    MP_TAC(SPECL [`t:byte list`;`T`;`pc:num`;`stk:int64`;`ra:int64`;`base:int64`;
       `xs:int64 list`;`z:int64`;`val(h:byte)`;`ht_value(val(h:byte))`;`tbl:int64`] HT_OPERAND_SCAN) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_DIGIT) THEN
      MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[ht_operand_changes;SOME_FLAGS]]]);;

let ht_operand_spec =
 `!bs pc stk ra base xs z tbl.
    LENGTH bs < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_operand_mc /\ read RIP s = word pc /\
          read RSP s = stk /\ read (memory :> bytes64 stk) s = ra /\
          read R8 s = base /\ read RCX s = word(LENGTH xs) /\ ht_arena base xs s /\
          read RDI s = word_sub z (word(LENGTH bs)) /\ read RSI s = word(LENGTH bs) /\
          read R9 s = word(2 EXP 59) /\ read RDX s = tbl /\ ht_digits tbl s /\ ht_shorts tbl s /\
          ht_input s (word_sub z (word(LENGTH bs))) bs)
     (ht_op_return z xs stk ra (ht_read_index (LENGTH xs) (MAP val bs)))
     ht_operand_changes`;;

let HT_OPERAND_SHORT_ZERO = prove
 (`!c. val(word_zx(word(ht_short c):int64):int32) = 0 <=> ht_short c = 0`,
  GEN_TAC THEN MP_TAC(SPEC `c:num` HT_SHORT_BOUND) THEN
  REWRITE_TAC[WORD_ZX_WORD;VAL_WORD;DIMINDEX_32;DIMINDEX_64] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n <= 10 ==> n < 2 EXP 32 /\ n < 2 EXP 64`]);;

let HT_OPERAND_HEAD_TAC =
  REWRITE_TAC[ht_op_regs;ht_arena;ht_digits;ht_shorts;HT_INPUT_CONS;ht_input] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM (ASSUME_TAC o SPEC `h:byte` o check (can (find_term ((=) `ht_short`)) o concl)) THEN
  X86_STEPS_TAC HT_OPERAND_EXEC [1;2] THEN
  SUBGOAL_THEN `~(val(word(SUC(LENGTH(t:byte list))):int64) = 0)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC];ALL_TAC] THEN
  X86_STEPS_TAC HT_OPERAND_EXEC [3] THEN X86_VSTEPS_TAC HT_OPERAND_EXEC [4] THEN
  SUBGOAL_THEN `read RAX s4 = word(ht_short(val(h:byte)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HT_OPERAND_ZX;MULT_CLAUSES;WORD_ADD;WORD_ADD_ASSOC;WORD_VAL;
                   HT_SHORT_WORD;WORD_ZX_0]; ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s4" THEN X86_STEPS_TAC HT_OPERAND_EXEC [5;6] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HT_OPERAND_SHORT_ZERO]) THEN HT_BRANCH_TAC `ht_short(val(h:byte)) = 0`;;

let HT_OPERAND_SUBROUTINE = prove
 (ht_operand_spec,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_operand_changes;SOME_FLAGS;LENGTH;MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[ht_arena;ht_digits;ht_shorts;ht_input;ht_read_index] THEN
    X86_SIM_TAC HT_OPERAND_EXEC (1--5) THEN ASM_REWRITE_TAC[ht_op_return;ht_op_found];ALL_TAC] THEN
  ASM_CASES_TAC `ht_short(val(h:byte)) = 0` THEN
  ASM_REWRITE_TAC[ht_read_index;HD;TL;NOT_CONS_NIL;GSYM NOT_LT] THENL
   [ENSURES_SEQUENCE_TAC `pc + 44`
     `\s. ht_op_regs pc stk ra base xs (val(h:byte)) s /\
          read RDI s = word_sub z (word(SUC(LENGTH(t:byte list)))) /\
          read RSI s = word(SUC(LENGTH t)) /\ read R9 s = word(2 EXP 59) /\
          read RDX s = tbl /\ ht_digits tbl s /\ ht_input s (word_sub z (word(LENGTH t))) t` THEN
    CONJ_TAC THENL
     [HT_OPERAND_HEAD_TAC THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[HT_OPERAND_ADVANCE]) THEN
      ASM_REWRITE_TAC[HT_OPERAND_ZX;word_zx;HT_OPERAND_ADVANCE];
      MP_TAC(SPECL [`h:byte`;`t:byte list`;`pc:num`;`stk:int64`;`ra:int64`;
        `base:int64`;`xs:int64 list`;`z:int64`;`tbl:int64`] HT_OPERAND_NUMBER) THEN
      ASM_CASES_TAC `val(h:byte) = 45` THEN ASM_REWRITE_TAC[ht_operand_changes;SOME_FLAGS]];
    ALL_TAC] THEN
  HT_OPERAND_HEAD_TAC THEN X86_STEPS_TAC HT_OPERAND_EXEC [7;8] THEN
  MP_TAC(SPEC `val(h:byte)` HT_SHORT_BOUND) THEN DISCH_TAC THEN
  HT_VAL_TAC [`ht_short(val(h:byte))`;`LENGTH(xs:int64 list)`] THEN
  HT_OPERAND_SPLIT `LENGTH(xs:int64 list) < ht_short(val(h:byte))` THENL
   [X86_STEPS_TAC HT_OPERAND_EXEC (9--11);
    X86_STEPS_TAC HT_OPERAND_EXEC [9;10] THEN X86_VSTEPS_TAC HT_OPERAND_EXEC [11] THEN
    SUBGOAL_THEN `read RAX s11 = EL (ht_short(val(h:byte))-1) (xs:int64 list)` ASSUME_TAC THENL
     [SUBGOAL_THEN `val(word_sub (word(LENGTH(xs:int64 list))) (word(ht_short(val(h:byte)))):int64) =
          LENGTH xs - 1 - (ht_short(val h)-1)` ASSUME_TAC THENL
       [SUBGOAL_THEN `ht_short(val(h:byte)) < 2 EXP 64` ASSUME_TAC THENL
         [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD_SUB_CASES;VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC];
        ASM_SIMP_TAC[ARITH_RULE `~(m=0) /\ ~(n < m) ==> m - 1 < n`]];
      ALL_TAC] THEN
    DISCARD_OLDSTATE_TAC "s11" THEN X86_STEPS_TAC HT_OPERAND_EXEC [12]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_op_return;ht_op_found;FST;SND;LENGTH_MAP;
    HT_OPERAND_ADVANCE;WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`]);;
