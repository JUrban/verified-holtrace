(* The fused record reader keeps the original address in RDI and
   scans with RCX. The consumed length follows from their difference. *)
needs "../../proof/record.ml";;
needs "../../proof/late_bytes.ml";;

let ht_frame_mc = define_assert_from_elf "ht_frame_mc" "../frame-byte.o"
 ([0x48;0x89;0xf9;0x48;0x89;0xf2;0x48;0x83;0xea;0x01;0x72;0x22;
   0x8a;0x01;0x48;0xff;0xc1;0x2c;0x20;0x3c;0x5e;0x76;0xef;0x3c;
   0xea;0x75;0x13;0x48;0x89;0xce;0x48;0x29;0xfe;0x48;0x83;0xee;
   0x02;0x72;0x07;0x0f;0xb6;0x07;0x48;0xff;0xc7;0xc3;0x31;0xc0;
   0xc3] @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_late_mc))));;

let HT_FRAME_EXEC = X86_MK_EXEC_RULE ht_frame_mc;;

let ht_framed = new_recursive_definition option_RECURSION
 `(ht_framed a n (c:byte) NONE s <=> read RAX s = word 0) /\
  (ht_framed a n c (SOME(p:byte list#byte list)) s <=>
     if n + LENGTH(FST p) = 0 then read RAX s = word 0 else
     read RAX s = word_zx c /\
     read RDI s = word_add a (word 1) /\
     read RSI s = word((n + LENGTH(FST p)) - 1) /\
     read RCX s = word_add a (word((n + LENGTH(FST p)) + 1)) /\
     read RDX s = word(LENGTH(SND p)))`;;

let HT_FRAME_STEP = prove
 (`!h bs a n c s. ht_print (val h) ==>
   (ht_framed a n c (ht_take_line (CONS h bs)) s <=>
    ht_framed a (n+1) c (ht_take_line bs) s)`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `~(val(h:byte) = 10)` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_print(val(h:byte))` THEN REWRITE_TAC[ht_print] THEN ARITH_TAC;ALL_TAC] THEN
  MP_TAC(ISPEC `ht_take_line bs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_take_line;ht_bind;ht_framed;FST;SND;LENGTH;
    ARITH_RULE `n+SUC m = (n+1)+m`; ARITH_RULE `~((n+1)+m = 0)`]);;

let HT_FRAME_PRINT = prove
 (`!c:byte. val(word_sub c (word 32)) < 94 \/
            val(word_sub (word_sub c (word 32)) (word 94)) = 0 <=> ht_print (val c)`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_SUB_CASES;DIMINDEX_8;
    VAL_WORD;ARITH;ht_print] THEN MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

let HT_FRAME_LF = prove
 (`!c:byte. val(word_sub (word_sub c (word 32)) (word 234)) = 0 <=> val c = 10`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_SUB_CASES;DIMINDEX_8;
    VAL_WORD;ARITH;ht_print] THEN MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

let ht_frame_loop =
 `!bs a count c pc stack ra. count + LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_frame_mc /\
           read RIP s = word(pc + 6) /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read RDI s = a /\ read (memory :> bytes8 a) s = c /\
           read RCX s = word_add a (word count) /\ read RDX s = word(LENGTH bs) /\
           ht_input s (word_add a (word count)) bs)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_framed a count c (ht_take_line bs) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_FRAME_AL = prove
 (`!(h:byte) (w:56 word). word(val(word_join w h:int64) MOD 256):byte = h`,
  REWRITE_TAC[REWRITE_RULE[DIMINDEX_8;ARITH] (INST_TYPE [`:8`,`:N`] WORD_MOD_SIZE);
              GSYM word_zx] THEN BITBLAST_TAC);;

let HT_FRAME_CF = prove
 (`!h:byte. ~(&(val h):int - &94 = &(val (word_sub h (word 94)))) <=> val h < 94`,
  REWRITE_TAC[VAL_WORD_SUB_CASES;VAL_WORD;DIMINDEX_8;ARITH] THEN
  GEN_TAC THEN MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let HT_FRAME_BYTE_TAC exec =
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec [1] THEN
  ABBREV_TAC `w:int64 = read RAX s1` THEN
  SUBGOAL_THEN `~(val(word(SUC(LENGTH(t:byte list))):int64) < 1)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `SUC(LENGTH(t:byte list)) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ARITH_TAC];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word(SUC count)) (word 1):int64 = word count`]) THEN
  X86_STEPS_TAC exec (2--7) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_FRAME_AL;HT_FRAME_CF;HT_FRAME_PRINT]) THEN
  FIRST_ASSUM (fun th -> if concl th = `ht_print(val(h:byte))` ||
    concl th = `~ht_print(val(h:byte))` then RULE_ASSUM_TAC(REWRITE_RULE[th])
    else failwith "print");;

let HT_FRAME_LOOP_TAC exec loop =
  REWRITE_TAC[SOME_FLAGS] THEN LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH] THEN DISCH_TAC THENL
   [REWRITE_TAC[ht_take_line;ht_framed] THEN X86_SIM_TAC exec (1--4);
    ALL_TAC] THEN
  ASM_CASES_TAC `ht_print(val(h:byte))` THENL
   [ASM_SIMP_TAC[HT_FRAME_STEP] THEN
    ENSURES_SEQUENCE_TAC loop
     `\s. read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = a /\ read (memory :> bytes8 a) s = c /\
          read RCX s = word_add a (word(count+1)) /\ read RDX s = word(LENGTH t) /\
          ht_input s (word_add a (word(count+1))) t` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[HT_INPUT_CONS;ht_input] THEN HT_FRAME_BYTE_TAC exec THEN
      ENSURES_FINAL_STATE_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
      ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[HT_INPUT_CONS;ht_input] THEN HT_FRAME_BYTE_TAC exec THEN
  X86_STEPS_TAC exec [8;9] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HT_FRAME_AL;HT_FRAME_LF]) THEN
  ASM_CASES_TAC `val(h:byte) = 10` THEN
  ASM_REWRITE_TAC[ASSUME `~ht_print(val(h:byte))`;ht_take_line;ht_framed;
                  LENGTH;ADD_CLAUSES;FST;SND] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `val(h:byte) = 10`]);
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(val(h:byte) = 10)`]) THEN
    X86_STEPS_TAC exec [10;11] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_take_line;ht_framed]] THEN
  X86_STEPS_TAC exec (10--13) THEN
  SUBGOAL_THEN `val(word(count+1):int64) < 2 <=> count = 0` ASSUME_TAC THENL
   [SUBGOAL_THEN `count + 1 < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ARITH_TAC];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub (word_add (word_add a (word count)) (word 1)) a:int64 = word(count+1)`;
    ASSUME `val(word(count+1):int64) < 2 <=> count = 0`]) THEN
  ASM_CASES_TAC `count = 0` THEN ASM_REWRITE_TAC[] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `count = 0`]) THEN
    X86_STEPS_TAC exec [14;15] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(count = 0)`]) THEN
    X86_STEPS_TAC exec (14--16) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `1 <= count` ASSUME_TAC THENL
     [MP_TAC (ASSUME `~(count = 0)`) THEN ARITH_TAC;
      ASM_REWRITE_TAC[WORD_SUB;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      CONJ_TAC THENL [BITBLAST_TAC;CONV_TAC WORD_RULE]]];;

let HT_FRAME_LOOP = prove
 (ht_frame_loop,HT_FRAME_LOOP_TAC HT_FRAME_EXEC `pc + 6`);;

let HT_FRAME_RECORD = prove
 (`!h bs a s.
    ht_record_result a (ht_take_record(CONS h bs)) s <=>
    ht_framed a 0 h (ht_take_line(CONS h bs)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_take_record] THEN
  MP_TAC(ISPEC `ht_take_line(CONS (h:byte) bs)` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `ys:byte list` (X_CHOOSE_THEN `rest:byte list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[ht_bind;ht_framed;ht_record_result;FST;SND;ADD_CLAUSES] THEN
  UNDISCH_TAC `ht_take_line(CONS (h:byte) bs) = SOME(ys,rest)` THEN
  STRUCT_CASES_TAC (ISPEC `ys:byte list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL;LENGTH;HD;TL;ht_record_result;FST;SND;NOT_SUC;SUC_SUB1;
    ARITH_RULE `SUC n + 1 = 2 + n`] THEN
  REWRITE_TAC[HT_TAKE_LINE;APPEND;CONS_11] THEN
  DISCH_THEN (SUBST1_TAC o CONJUNCT1 o CONJUNCT1) THEN REFL_TAC);;

let ht_frame_spec = subst [`ht_frame_mc`,`ht_record_mc`] ht_record_spec;;

let HT_FRAME_SUBROUTINE = prove
 (ht_frame_spec,
  REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_take_record;ht_take_line;ht_record_result;ht_bind;LENGTH;ht_input] THEN
    REPEAT STRIP_TAC THEN X86_SIM_TAC HT_FRAME_EXEC (1--6);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:byte`;`t:byte list`] THEN DISCH_THEN(K ALL_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[HT_FRAME_RECORD] THEN ENSURES_SEQUENCE_TAC `pc + 6`
   `\s. read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
        read RDI s = a /\ read (memory :> bytes8 a) s = h /\
        read RCX s = a /\ read RDX s = word(LENGTH(CONS (h:byte) t)) /\
        ht_input s a (CONS h t)` THEN CONJ_TAC THENL
   [REWRITE_TAC[HT_INPUT_CONS;ht_input] THEN X86_SIM_TAC HT_FRAME_EXEC [1;2];
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]` THEN
    CONJ_TAC THENL [REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC;ALL_TAC] THEN
    MATCH_MP_TAC (REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0]
      (SPECL [`CONS (h:byte) t`;`a:int64`;`0`;`h:byte`] HT_FRAME_LOOP)) THEN
    ASM_REWRITE_TAC[]]);;
