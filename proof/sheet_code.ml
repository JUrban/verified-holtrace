(* One streaming prologue. Only the result length and the scratch
   bytes may change in memory. All runtime arguments survive. *)
needs "../../proof/index.ml";;
needs "../../proof/sheet.ml";;

let ht_sheet_mc = define_assert_from_elf "ht_sheet_mc" "../sheet.o"
 [0x49;0x89;0xda;0x4c;0x8b;0x7f;0x20;0x4d;0x89;0xfb;0x4d;0x85;0xf6;
  0x74;0x43;0x41;0x0f;0xb6;0x02;0x83;0xf8;0x41;0x74;0x19;0x83;0xf8;
  0x43;0x74;0x14;0x4d;0x85;0xf6;0x74;0x30;0x41;0x80;0x3a;0x0a;0x4d;
  0x8d;0x52;0x01;0x74;0x21;0x49;0xff;0xce;0xeb;0xec;0x4d;0x85;0xf6;
  0x74;0x1c;0x41;0x0f;0xb6;0x02;0x41;0x88;0x03;0x49;0xff;0xc2;0x49;
  0xff;0xc3;0x83;0xf8;0x0a;0x74;0x05;0x49;0xff;0xce;0xeb;0xe4;0x49;
  0xff;0xce;0xeb;0xb8;0x4d;0x29;0xfb;0x4c;0x89;0x5f;0x28];;

let HT_SHEET_EXEC = X86_MK_EXEC_RULE ht_sheet_mc;;

let ht_sheet_pc = new_definition
 `ht_sheet_pc m = if m = 2 then 10 else if m = 1 then 49 else 29`;;

let ht_sheet_step_spec =
 `!m h bs a b p n pc.
    LENGTH p + SUC (LENGTH bs) <= n /\ n < 2 EXP 64 /\
    nonoverlapping (b,n) (a,SUC (LENGTH bs)) /\ nonoverlapping (b,n) (word pc,89)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\
           read RIP s = word(pc + ht_sheet_pc m) /\ read R10 s = a /\
           read R11 s = word_add b (word(LENGTH p)) /\
           read R14 s = word(SUC(LENGTH bs)) /\
           ht_input s a (CONS h bs) /\ ht_input s b p)
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\
           read RIP s = word(pc + ht_sheet_pc (ht_sheet_next m (val h))) /\
           read R10 s = word_add a (word 1) /\
           read R11 s = word_add b (word(LENGTH (if ht_sheet_take m (val h) then APPEND p [h] else p))) /\
           read R14 s = word(LENGTH bs) /\
           ht_input s (word_add a (word 1)) bs /\
           ht_input s b (if ht_sheet_take m (val h) then APPEND p [h] else p))
      (MAYCHANGE [RIP;R10;R11;R14;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(b,n)])`;;

let HT_SHEET_ZF_TAC =
  RULE_ASSUM_TAC (SIMP_RULE[VAL_WORD_SUB_EQ_0;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;DIMINDEX_64;
    WORD_ZX_ZX;WORD_ZX_TRIVIAL;ARITH;WORD_REDUCE_CONV `val(word 10:int32)`;
    WORD_REDUCE_CONV `val(word 10:byte)`;WORD_REDUCE_CONV `val(word 65:int32)`;
    WORD_REDUCE_CONV `val(word 67:int32)`;
    MATCH_MP MOD_LT (REWRITE_RULE[DIMINDEX_8;ARITH] (ISPEC `h:byte` VAL_BOUND))]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_VAL]);;

let HT_SHEET_STEP = prove
 (ht_sheet_step_spec,
  REWRITE_TAC[SOME_FLAGS;HT_INPUT_CONS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(word(SUC(LENGTH(bs:byte list))):int64) = 0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `SUC (LENGTH(bs:byte list)) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC]];ALL_TAC] THEN
  let run k i =
    X86_STEPS_TAC HT_SHEET_EXEC (k--(k+i-1)) THEN HT_SHEET_ZF_TAC THEN
    ASM_CASES_TAC `val(h:byte) = 10` THEN
    TRY (FIRST_ASSUM (fun th -> if concl th = `val(h:byte) = 10` then
      FIRST_ASSUM (fun i -> CONTR_TAC (REWRITE_RULE[th;ARITH] i)) else failwith "lf")) THEN ASM_REWRITE_TAC[ARITH] THEN FIRST_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THEN
    X86_STEPS_TAC HT_SHEET_EXEC (k+i--(k+i+2)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ARITH;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
        WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`] THEN
    REWRITE_TAC[LENGTH;READ_COMPONENT_COMPOSE;bytelist_clauses] in
  let enter = ASM_REWRITE_TAC[ht_sheet_pc;ht_sheet_next;ht_sheet_take;ARITH;
      LENGTH_APPEND;LENGTH;HT_INPUT_APPEND;HT_INPUT_CONS] THEN REWRITE_TAC[ht_input] THEN
      ENSURES_INIT_TAC "s0" in
  let test i c =
    X86_STEPS_TAC HT_SHEET_EXEC i THEN HT_SHEET_ZF_TAC THEN
    FIRST_ASSUM (fun th -> if concl th = c || concl th = mk_neg c
      then RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th else failwith "tag") in
  ASM_CASES_TAC `m = 1` THENL [enter THEN run 1 7;ALL_TAC] THEN
  ASM_CASES_TAC `m = 2` THENL [ALL_TAC;enter THEN run 1 4] THEN
  ASM_CASES_TAC `val(h:byte) = 65` THENL
   [enter THEN test (1--4) `val(h:byte) = 65` THEN X86_STEPS_TAC HT_SHEET_EXEC [5] THEN run 6 7;
    ASM_CASES_TAC `val(h:byte) = 67` THEN enter THEN test (1--4) `val(h:byte) = 65` THEN
    test [5;6] `val(h:byte) = 67` THEN X86_STEPS_TAC HT_SHEET_EXEC [7] THENL
     [run 8 7;run 8 4]]);;

let HT_SHEET_LOOP = prove
 (`!bs m a b p n pc.
    LENGTH p + LENGTH bs <= n /\ n < 2 EXP 64 /\
    nonoverlapping (b,n) (a,LENGTH bs) /\ nonoverlapping (b,n) (word pc,89)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\
           read RIP s = word(pc + ht_sheet_pc m) /\ read R10 s = a /\
           read R11 s = word_add b (word(LENGTH p)) /\
           read R14 s = word(LENGTH bs) /\
           ht_input s a bs /\ ht_input s b p)
      (\s. read RIP s = word(pc + 82) /\
           read R11 s = word_add b (word(LENGTH (APPEND p (ht_sheet val m bs)))) /\
           ht_input s b (APPEND p (ht_sheet val m bs)))
      (MAYCHANGE [RIP;R10;R11;R14;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(b,n)])`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;SOME_FLAGS] THEN STRIP_TAC THENL
   [REWRITE_TAC[ht_sheet;APPEND_NIL;ht_sheet_pc;ht_input;SOME_FLAGS] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN X86_SIM_TAC HT_SHEET_EXEC [1;2];
    ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + ht_sheet_pc (ht_sheet_next m (val(h:byte)))`
    `\s. read R10 s = word_add a (word 1) /\
         read R11 s = word_add b (word(LENGTH (if ht_sheet_take m (val h) then APPEND p [h] else p))) /\
         read R14 s = word(LENGTH(t:byte list)) /\
         ht_input s (word_add a (word 1)) t /\
         ht_input s b (if ht_sheet_take m (val h) then APPEND p [h] else p)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_SHEET_STEP) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`ht_sheet_next m (val(h:byte))`;`word_add a (word 1):int64`;
    `b:int64`;`if ht_sheet_take m (val h) then APPEND p [h:byte] else p`;`n:num`;`pc:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ASM_ARITH_TAC;
      NONOVERLAPPING_TAC];
    REWRITE_TAC[ht_sheet;LET_DEF;LET_END_DEF] THEN COND_CASES_TAC THEN
    REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;SOME_FLAGS]]);;

let HT_SHEET_CODE = prove
 (`!bs a b f pc.
    LENGTH bs < 2 EXP 64 /\
    nonoverlapping (b,LENGTH bs) (a,LENGTH bs) /\
    nonoverlapping (b,LENGTH bs) (word pc,89) /\
    nonoverlapping (b,LENGTH bs) (word_add f (word 40),8) /\
    nonoverlapping (word_add f (word 40),8) (word pc,89)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\ read RIP s = word pc /\
           read RBX s = a /\ read RDI s = f /\ read R14 s = word(LENGTH bs) /\
           read (memory :> bytes64 (word_add f (word 32))) s = b /\ ht_input s a bs)
      (\s. read RIP s = word(pc + 89) /\
           read (memory :> bytes64 (word_add f (word 40))) s = word(LENGTH (ht_sheet val 2 bs)) /\
           ht_input s b (ht_sheet val 2 bs))
      (MAYCHANGE [RIP;R10;R11;R14;R15;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(b,LENGTH bs)] ,, MAYCHANGE [memory :> bytes64 (word_add f (word 40))])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 10`
    `\s. read R10 s = a /\ read R11 s = b /\ read R14 s = word(LENGTH(bs:byte list)) /\
         read R15 s = b /\ read RDI s = f /\ ht_input s a bs` THEN
  CONJ_TAC THENL [REWRITE_TAC[ht_input] THEN X86_SIM_TAC HT_SHEET_EXEC [1;2;3];ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 82`
    `\s. read R11 s = word_add b (word(LENGTH (ht_sheet val 2 (bs:byte list)))) /\
         read R15 s = b /\ read RDI s = f /\ ht_input s b (ht_sheet val 2 bs)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`bs:byte list`;`2`;`a:int64`;`b:int64`;`[]:byte list`;`LENGTH(bs:byte list)`;`pc:num`]
            HT_SHEET_LOOP) THEN
    ASM_REWRITE_TAC[ht_sheet_pc;LENGTH;APPEND;WORD_ADD_0;ARITH;ADD_CLAUSES;LE_REFL;SOME_FLAGS] THEN
    ENSURES_SUBLEMMA_TAC (MATCH_MP bytes_loaded_update (fst HT_SHEET_EXEC)) "s0" "s1" THEN
    ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded;bytes_loaded_nil] THEN ASM_REWRITE_TAC[bytes_loaded;GSYM ht_input];
    MP_TAC(ISPECL [`bs:byte list`;`val:byte->num`;`2`] HT_SHEET_LENGTH) THEN DISCH_TAC THEN
    REWRITE_TAC[ht_input] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SHEET_EXEC [1;2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) x:int64 = y`]]);;
