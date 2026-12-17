(* A reusable machine loop for the numeric format of real library traces. *)
needs "../../proof/numbers.ml";;
needs "../../proof/walk.ml";;

let ht_scan_mc = define_assert_from_elf "ht_scan_mc" "../scan.o"
 [0x31;0xc0;0x48;0x85;0xf6;0x74;0x72;0x48;0x0f;0xb6;
  0x0f;0x48;0x0f;0xb6;0x0c;0x0a;0x48;0x83;0xf9;0x20;
  0x74;0x63;0x48;0xc1;0xe0;0x05;0x48;0x8d;0x04;0x01;
  0x48;0xff;0xc7;0x48;0xff;0xce;0x48;0x85;0xf6;0x74;
  0x50;0x48;0x0f;0xb6;0x0f;0x48;0x0f;0xb6;0x0c;0x0a;
  0x48;0x83;0xf9;0x20;0x74;0x41;0x48;0xc1;0xe0;0x05;
  0x48;0x8d;0x04;0x01;0x48;0xff;0xc7;0x48;0xff;0xce;
  0x48;0x85;0xf6;0x74;0x2e;0x48;0x0f;0xb6;0x0f;0x48;
  0x0f;0xb6;0x0c;0x0a;0x48;0x83;0xf9;0x20;0x74;0x1f;
  0x49;0x89;0xc0;0x49;0xc1;0xe8;0x3b;0x75;0x0f;0x48;
  0xc1;0xe0;0x05;0x48;0x01;0xc8;0x48;0xff;0xc7;0x48;
  0xff;0xce;0xeb;0xd4;0x48;0xc7;0xc6;0xff;0xff;0xff;
  0xff;0x48;0x89;0xf2;0xc3];;
let HT_SCAN_EXEC = X86_MK_CORE_EXEC_RULE ht_scan_mc;;

let ht_class = new_definition
 `ht_class c = if ht_digit c then ht_value c else 32`;;

let ht_digits = new_definition
 `ht_digits tbl s <=>
    !c:byte. read (memory :> bytes8 (word_add tbl (word_zx c))) s =
               word (ht_class (val c))`;;

let HT_CLASS = prove
 (`!c. word_zx(word(ht_class c):byte):int64 = word(ht_class c) /\
       (word(ht_class c):int64 = word 32 <=> ~ht_digit c)`,
  GEN_TAC THEN MP_TAC(SPEC `c:num` HT_DIGIT) THEN
  REWRITE_TAC[ht_class; WORD_ZX_WORD; GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;DIMINDEX_8] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `n < 32 ==> n < 256 /\ n < 18446744073709551616`] THEN
  ARITH_TAC);;

let HT_SHIFT_TEST = prove
 (`!a. a < 2 EXP 64 ==>
    (val(word_ushr (word a:int64) 59) = 0 <=> a < 2 EXP 59)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VAL_WORD_USHR; VAL_WORD; DIMINDEX_64;
     MOD_LT; DIV_EQ_0; EXP_EQ_0; ARITH_EQ]);;

let ht_scan_result = new_definition
 `ht_scan_result xs a s <=>
   if FST(ht_scan xs a) < 2 EXP 64 then
     read RAX s = word(FST(ht_scan xs a)) /\
     read RDX s = word(LENGTH(SND(ht_scan xs a)))
   else read RDX s = word 18446744073709551615`;;

let HT_NEXT_DIGIT_TAC =
  REWRITE_TAC[HT_INPUT_CONS;ht_input;ht_digits] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM (ASSUME_TAC o SPEC `h:byte`) THEN
  X86_STEPS_TAC HT_SCAN_EXEC (1--2) THEN
  SUBGOAL_THEN `~(val(word (SUC (LENGTH(t:byte list))):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SIMP_TAC[VAL_WORD;DIMINDEX_64] THEN
    SUBGOAL_THEN `SUC (LENGTH (t:byte list)) MOD 2 EXP 64 = SUC (LENGTH t)` (fun th -> REWRITE_TAC[th;NOT_SUC]) THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X86_STEPS_TAC HT_SCAN_EXEC [3] THEN
  X86_VSTEPS_TAC HT_SCAN_EXEC [4] THEN
  SUBGOAL_THEN `read RCX s4 = word(ht_class(val(h:byte)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES;WORD_VAL;HT_CLASS];ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s4" THEN
  X86_STEPS_TAC HT_SCAN_EXEC [5;6] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_CLASS]) THEN
  FIRST_ASSUM (fun th ->
    let t = concl th in
    if t = `ht_digit(val(h:byte))` || t = `~ht_digit(val(h:byte))` then
      (RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) else failwith "digit");;

let HT_DIGIT_STEP = prove
 (`!c xs a s. ht_digit c ==>
    (ht_scan_result (CONS c xs) a s <=> ht_scan_result xs (32*a+ht_value c) s)`,
  SIMP_TAC[ht_scan_result;ht_scan]);;

let HT_OVERFLOW = prove
 (`!xs a s. ~(a < 2 EXP 64) ==>
    (ht_scan_result xs a s <=> read RDX s = word 18446744073709551615)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`xs:num list`;`a:num`] HT_SCAN) THEN
  REWRITE_TAC[ht_scan_result] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let HT_SHR_TAC =
  X86_STEPS_TAC HT_SCAN_EXEC (7--9) THEN
  FIRST_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP HT_SHIFT_TEST th])) THEN
  FIRST_ASSUM (fun th ->
    let t = concl th in
    if t = `acc < 2 EXP 59` || t = `~(acc < 2 EXP 59)` then
      RULE_ASSUM_TAC(REWRITE_RULE[th]) else failwith "shift");;

let HT_SCAN_LOOP = prove
 (`!bs a tbl acc pc. LENGTH bs < 2 EXP 64 - 1 /\ acc < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) (BUTLAST ht_scan_mc) /\
           read RIP s = word(pc + 70) /\ read RDI s = a /\
           read RSI s = word(LENGTH bs) /\ read RDX s = tbl /\
           read RAX s = word acc /\ ht_input s a bs /\ ht_digits tbl s)
      (\s. read RIP s = word(pc + 124) /\ ht_scan_result (MAP val bs) acc s)
      (MAYCHANGE [RIP;RAX;RCX;RDI;RSI;RDX;R8] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS;fst HT_SCAN_EXEC] THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;MAP] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[ht_scan_result;ht_scan;LENGTH] THEN
    X86_SIM_TAC HT_SCAN_EXEC (1--3);
    ALL_TAC] THEN
  ASM_CASES_TAC `ht_digit(val(h:byte))` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[ht_scan_result;ht_scan;LENGTH;LENGTH_MAP] THEN
    HT_NEXT_DIGIT_TAC THEN
    X86_STEPS_TAC HT_SCAN_EXEC [7] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[HT_DIGIT_STEP] THEN
  ASM_CASES_TAC `acc < 2 EXP 59` THENL
   [ENSURES_SEQUENCE_TAC `pc + 70`
     `\s. read RDI s = word_add a (word 1) /\
          read RSI s = word(LENGTH t) /\ read RDX s = tbl /\
          read RAX s = word (32 * acc + ht_value (val (h:byte))) /\
          ht_input s (word_add a (word 1)) t /\ ht_digits tbl s` THEN
    CONJ_TAC THENL
     [HT_NEXT_DIGIT_TAC THEN HT_SHR_TAC THEN
      X86_STEPS_TAC HT_SCAN_EXEC (10--14) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_SHL_WORD;GSYM WORD_ADD;ht_class;ARITH] THEN
      CONV_TAC WORD_RULE;
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HT_SHIFT_BOUND] THEN ASM_ARITH_TAC];
    ASM_SIMP_TAC[HT_OVERFLOW;HT_SHIFT_BOUND] THEN
    HT_NEXT_DIGIT_TAC THEN HT_SHR_TAC THEN
    X86_STEPS_TAC HT_SCAN_EXEC [10;11] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* Each unrolled step reserves five accumulator bits for its digit. *)
let ht_unroll startpc bits nextpc next = prove
 (subst [mk_small_numeral startpc,`startpc:num`; mk_small_numeral bits,`bits:num`]
    `!bs a tbl acc pc. LENGTH bs < 2 EXP 64 - 1 /\ acc < 2 EXP bits ==>
    ensures x86
      (\s. bytes_loaded s (word pc) (BUTLAST ht_scan_mc) /\
           read RIP s = word(pc + startpc) /\ read RDI s = a /\
           read RSI s = word(LENGTH bs) /\ read RDX s = tbl /\
           read RAX s = word acc /\ ht_input s a bs /\ ht_digits tbl s)
      (\s. read RIP s = word(pc + 124) /\ ht_scan_result (MAP val bs) acc s)
      (MAYCHANGE [RIP;RAX;RCX;RDI;RSI;RDX;R8] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS;fst HT_SCAN_EXEC] THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;MAP] THEN
  STRIP_TAC THEN (SUBGOAL_THEN `acc < 2 EXP 64` ASSUME_TAC THENL
    [ASM_ARITH_TAC;ALL_TAC]) THENL
   [ASM_REWRITE_TAC[ht_scan_result;ht_scan;LENGTH] THEN
    X86_SIM_TAC HT_SCAN_EXEC (1--3);
    ALL_TAC] THEN
  ASM_CASES_TAC `ht_digit(val(h:byte))` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[ht_scan_result;ht_scan;LENGTH;LENGTH_MAP] THEN
    HT_NEXT_DIGIT_TAC THEN
    X86_STEPS_TAC HT_SCAN_EXEC [7] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[HT_DIGIT_STEP] THEN
  ENSURES_SEQUENCE_TAC (subst [mk_small_numeral nextpc,`off:num`] `pc + off`)
     `\s. read RDI s = word_add a (word 1) /\
          read RSI s = word(LENGTH t) /\ read RDX s = tbl /\
          read RAX s = word (32 * acc + ht_value (val (h:byte))) /\
          ht_input s (word_add a (word 1)) t /\ ht_digits tbl s` THEN
  CONJ_TAC THENL
   [HT_NEXT_DIGIT_TAC THEN
    X86_STEPS_TAC HT_SCAN_EXEC (7--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_SHL_WORD;GSYM WORD_ADD;ht_class;ARITH] THEN
    CONV_TAC WORD_RULE;
    MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] next) THEN
    MP_TAC (SPEC `val (h:byte)` HT_DIGIT) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let HT_SCAN_SECOND = ht_unroll 36 59 70 HT_SCAN_LOOP;;
let HT_SCAN_FIRST = ht_unroll 2 54 36 HT_SCAN_SECOND;;

let HT_SCAN_CORE = prove
 (`!bs a tbl pc. LENGTH bs < 2 EXP 64 - 1 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) (BUTLAST ht_scan_mc) /\
           read RIP s = word pc /\ C_ARGUMENTS [a;word(LENGTH bs);tbl] s /\
           ht_input s a bs /\ ht_digits tbl s)
      (\s. read RIP s = word(pc + 124) /\ ht_scan_result (MAP val bs) 0 s)
      (MAYCHANGE [RIP;RAX;RCX;RDI;RSI;RDX;R8] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 2`
    `\s. read RDI s = a /\ read RSI s = word(LENGTH bs) /\
         read RDX s = tbl /\ read RAX s = word 0 /\
         ht_input s a bs /\ ht_digits tbl s` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_input;ht_digits;fst HT_SCAN_EXEC] THEN
    X86_SIM_TAC HT_SCAN_EXEC [1];
    MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_SCAN_FIRST) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let HT_SCAN_SUBROUTINE = prove
 (`!bs a tbl pc stackpointer returnaddress. LENGTH bs < 2 EXP 64 - 1 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_scan_mc /\
           read RIP s = word pc /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl] s /\
           ht_input s a bs /\ ht_digits tbl s)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           ht_scan_result (MAP val bs) 0 s)
      (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`,
  REWRITE_TAC[ht_scan_result] THEN
  X86_PROMOTE_RETURN_NOSTACK_TAC ht_scan_mc
    (REWRITE_RULE[ht_scan_result] HT_SCAN_CORE));;

let ht_check_digits file =
  let ic = open_in_bin file in
  if in_channel_length ic <> 256 then failwith "digit table length";
  for i = 0 to 255 do
    let x = mk_small_numeral i and c = mk_small_numeral(input_byte ic) in
    let statement = mk_eq(mk_comb(`ht_class`,x),c) in
    ignore(prove(statement,
       REWRITE_TAC[ht_class;ht_digit;ht_value] THEN CONV_TAC NUM_REDUCE_CONV))
  done;
  close_in ic;;
