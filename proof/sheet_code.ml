(* One streaming prologue. Only the result length and the scratch
   bytes may change in memory. All runtime arguments survive. *)
needs "../../proof/index.ml";;
needs "../../proof/sheet.ml";;

let ht_sheet_mc = define_assert_from_elf "ht_sheet_mc" "../sheet.o"
 [0x49;0x89;0xda;0x4c;0x8b;0x5f;0x20;0x4d;0x85;0xf6;0x74;0x43;0x41;
  0x0f;0xb6;0x02;0x83;0xf8;0x41;0x74;0x19;0x83;0xf8;0x43;0x74;0x14;
  0x4d;0x85;0xf6;0x74;0x30;0x41;0x80;0x3a;0x0a;0x4d;0x8d;0x52;0x01;
  0x74;0x21;0x49;0xff;0xce;0xeb;0x23;0x4d;0x85;0xf6;0x74;0x1c;0x41;
  0x0f;0xb6;0x02;0x41;0x88;0x03;0x49;0xff;0xc2;0x49;0xff;0xc3;0x83;
  0xf8;0x0a;0x74;0x05;0x49;0xff;0xce;0xeb;0xe4;0x49;0xff;0xce;0xeb;
  0xb8;0xeb;0x5e;0x49;0x83;0xfe;0x11;0x72;0xc3;0x4d;0x85;0xff;0x74;
  0xbe;0xb8;0x0a;0x41;0x0a;0x41;0xc5;0xf9;0x6e;0xc0;0xc5;0xf9;0x70;
  0xc0;0x00;0xb8;0x0a;0x43;0x0a;0x43;0xc5;0xf9;0x6e;0xc8;0xc5;0xf9;
  0x70;0xc9;0x00;0xc4;0xc1;0x79;0x75;0x12;0xc4;0xc1;0x79;0x75;0x5a;
  0x01;0xc4;0xc1;0x71;0x75;0x22;0xc4;0xc1;0x71;0x75;0x6a;0x01;0xc5;
  0xe9;0xeb;0xd3;0xc5;0xd9;0xeb;0xe5;0xc5;0xe9;0xeb;0xd4;0xc4;0xe2;
  0x79;0x17;0xd2;0x0f;0x85;0x75;0xff;0xff;0xff;0x49;0x83;0xc2;0x10;
  0x49;0x83;0xee;0x10;0xeb;0xa2;0x4c;0x2b;0x5f;0x20;0x4c;0x89;0x5f;
  0x28];;

let HT_SHEET_EXEC = X86_MK_EXEC_RULE ht_sheet_mc;;

let ht_sheet_pc = new_definition
 `ht_sheet_pc m = if m = 2 then 7 else if m = 1 then 46 else 26`;;

let ht_sheet_loop_pc = new_definition
 `ht_sheet_loop_pc m = if m = 2 then 7 else if m = 1 then 46 else 81`;;

let ht_sheet_step_spec =
 `!m h bs a b p n pc.
    LENGTH p + SUC (LENGTH bs) <= n /\ n < 2 EXP 64 /\
    nonoverlapping (b,n) (a,SUC (LENGTH bs)) /\ nonoverlapping (b,n) (word pc,183)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\
           read RIP s = word(pc + ht_sheet_pc m) /\ read R10 s = a /\
           read R11 s = word_add b (word(LENGTH p)) /\
           read R14 s = word(SUC(LENGTH bs)) /\
           ht_input s a (CONS h bs) /\ ht_input s b p)
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\
           read RIP s = word(pc + ht_sheet_loop_pc (ht_sheet_next m (val h))) /\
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
  let enter = ASM_REWRITE_TAC[ht_sheet_pc;ht_sheet_loop_pc;ht_sheet_next;ht_sheet_take;ARITH;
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

let HT_JOIN16_ZERO = prove
 (`!x:int16. !y:int16. ((word_join x y:int32) = word 0 <=> x = word 0 /\ y = word 0)`,
  CONV_TAC WORD_BLAST);;
let HT_JOIN32_ZERO = prove
 (`!x:int32. !y:int32. ((word_join x y:int64) = word 0 <=> x = word 0 /\ y = word 0)`,
  CONV_TAC WORD_BLAST);;
let HT_JOIN64_ZERO = prove
 (`!x:int64. !y:int64. ((word_join x y:int128) = word 0 <=> x = word 0 /\ y = word 0)`,
  CONV_TAC WORD_BLAST);;
let HT_MARK_ZERO = prove
 (`!p. ((if p then word 65535 else word 0):int16) = word 0 <=> ~p`,
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

(* Little-endian words 0x410a and 0x430a encode LF A and LF C.
   The two loads test the even and odd starting positions. *)
let ht_lane_clear = new_definition
 `ht_lane_clear (x:int128) (k:int16) <=>
    ~(k = word_subword x (112,16)) /\
    ~(k = word_subword x (96,16)) /\
    ~(k = word_subword x (80,16)) /\
    ~(k = word_subword x (64,16)) /\
    ~(k = word_subword x (48,16)) /\
    ~(k = word_subword x (32,16)) /\
    ~(k = word_subword x (16,16)) /\
    ~(k = word_subword x (0,16))`;;

let ht_vector_clear = new_definition
 `ht_vector_clear x y <=>
    ht_lane_clear x (word 16650) /\ ht_lane_clear y (word 16650) /\
    ht_lane_clear x (word 17162) /\ ht_lane_clear y (word 17162)`;;

let HT_PAIR_TAG = prove
 (`!x y:byte.
   (word 16650:int16 = word_join y (x:byte) <=> x = word 10 /\ y = word 65) /\
   (word 17162:int16 = word_join y x <=> x = word 10 /\ y = word 67)`,
  BITBLAST_TAC);;

let HT_SHEET_DROP = prove
 (`!x:byte. !y t. ~(x = word 10 /\ y = word 65) /\ ~(x = word 10 /\ y = word 67)
    ==> ht_sheet val 0 (CONS x (CONS y t)) = ht_sheet val 0 (CONS y t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sheet;ht_sheet_next;ht_sheet_take;LET_DEF;LET_END_DEF;ARITH] THEN
  SUBGOAL_THEN `!b:byte. (val b = 10 <=> b = word 10) /\
             (val b = 65 <=> b = word 65) /\ (val b = 67 <=> b = word 67)`
    (fun th -> REWRITE_TAC[th]) THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `x:byte = word 10` THEN ASM_REWRITE_TAC[ARITH] THEN
  SIMP_TAC[DE_MORGAN_THM;ARITH]);;

(* At least 17 bytes remain. The byte at position 16 is read but
   left for the next iteration. Even when position 15 is LF, the
   last comparison justifies resuming in skip mode. *)
let HT_SHEET_WINDOW = prove
 (`!s a bs.
    17 <= LENGTH bs /\ ht_input s a bs /\
    ht_vector_clear (read (memory :> bytes128 a) s)
      (read (memory :> bytes128 (word_add a (word 1))) s)
    ==> ?t. LENGTH bs = 16 + LENGTH t /\
            ht_input s (word_add a (word 16)) t /\
            ht_sheet val 0 bs = ht_sheet val 0 t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  let tail i = if i = 0 then `bs:byte list` else mk_var("tail"^string_of_int i,`:byte list`) in
  MAP_EVERY (fun i ->
    MP_TAC(ISPEC (tail i) list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN (mk_var("b"^string_of_int i,`:byte`)) (X_CHOOSE_THEN (tail(i+1)) SUBST_ALL_TAC))) THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LENGTH;ARITH]) THEN CONTR_TAC (ASSUME `F`);ALL_TAC])
    (0--16) THEN
  REWRITE_TAC[HT_INPUT_CONS;ht_vector_clear;ht_lane_clear;
    el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);
    el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[WORD_SUBWORD_TRIVIAL;DIMINDEX_16;HT_PAIR_TAG] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN EXISTS_TAC `CONS (b16:byte) tail17` THEN
  REWRITE_TAC[HT_INPUT_CONS;LENGTH;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  ASM_SIMP_TAC[HT_SHEET_DROP] THEN ARITH_TAC);;

let ht_probe_after = new_definition
 `ht_probe_after pc a bs s <=>
    bytes_loaded s (word pc) ht_sheet_mc /\
    (read RIP s = word(pc + 26) /\ read R10 s = a /\
     read R14 s = word(LENGTH bs) /\ ht_input s a bs \/
     ?t. LENGTH bs = 16 + LENGTH t /\ ht_sheet val 0 bs = ht_sheet val 0 t /\
         read RIP s = word(pc + 81) /\ read R10 s = word_add a (word 16) /\
         read R14 s = word(LENGTH t) /\ ht_input s (word_add a (word 16)) t)`;;

let ht_sheet_probe_spec =
 `!a bs pc. LENGTH bs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sheet_mc /\
          read RIP s = word(pc + 81) /\ read R10 s = a /\
          read R14 s = word(LENGTH bs) /\ ht_input s a bs)
     (ht_probe_after pc a bs)
     (MAYCHANGE [RIP;R10;R14;RAX] ,, MAYCHANGE [ZMM0;ZMM1;ZMM2;ZMM3;ZMM4;ZMM5] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_SHEET_PROBE = prove
 (ht_sheet_probe_spec,
  REWRITE_TAC[SOME_FLAGS;ht_probe_after;ht_input] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SHEET_EXEC [1] THEN
  RULE_ASSUM_TAC (SIMP_RULE[VAL_WORD;MOD_LT;DIMINDEX_64;ASSUME `LENGTH(bs:byte list) < 2 EXP 64`]) THEN
  let branch cond n =
    ASM_CASES_TAC cond THEN
    FIRST_ASSUM (fun h -> if concl h = cond || concl h = mk_neg cond then
      RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h else failwith "branch") THEN
    X86_STEPS_TAC HT_SHEET_EXEC [n] THENL
     [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_probe_after;ht_input];ALL_TAC] in
  branch `LENGTH(bs:byte list) < 17` 2 THEN
  X86_STEPS_TAC HT_SHEET_EXEC [3] THEN
  branch `read ZF s3` 4 THEN
  ABBREV_TAC `x = read (memory :> bytes128 a) s4` THEN
  ABBREV_TAC `y = read (memory :> bytes128 (word_add a (word 1))) s4` THEN
  X86_STEPS_TAC HT_SHEET_EXEC (5--18) THEN
  SUBGOAL_THEN `read ZF s18 <=> ht_vector_clear x y` ASSUME_TAC THENL
   [ASM_SIMP_TAC[WORD_ZX_ZX;WORD_ZX_TRIVIAL;DIMINDEX_128;DIMINDEX_256;DIMINDEX_512;ARITH;
     VAL_EQ_0;WORD_AND_REFL;WORD_OR_EQ_0;HT_JOIN64_ZERO;HT_JOIN32_ZERO;HT_JOIN16_ZERO;
     HT_MARK_ZERO;ht_vector_clear;ht_lane_clear;CONJ_ASSOC];ALL_TAC] THEN
  ASM_CASES_TAC `ht_vector_clear x y` THENL
   [SUBGOAL_THEN `?t. LENGTH(bs:byte list) = 16 + LENGTH t /\
      ht_input s18 (word_add a (word 16)) t /\ ht_sheet val 0 bs = ht_sheet val 0 t`
     (X_CHOOSE_THEN `t:byte list` STRIP_ASSUME_TAC) THENL
     [MATCH_MP_TAC HT_SHEET_WINDOW THEN ASM_REWRITE_TAC[ht_input] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `read ZF s18` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th)
       THENL [GEN_REWRITE_TAC TOP_DEPTH_CONV [ASSUME `read ZF s18 <=> ht_vector_clear x y`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ht_input]) THEN
    X86_STEPS_TAC HT_SHEET_EXEC (19--22) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_probe_after;ht_input] THEN DISJ2_TAC THEN EXISTS_TAC `t:byte list` THEN
    ASM_REWRITE_TAC[WORD_RULE `word_sub (word(16+n)) (word 16):int64 = word n`];
    SUBGOAL_THEN `~read ZF s18` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th)
       THENL [GEN_REWRITE_TAC TOP_DEPTH_CONV [ASSUME `read ZF s18 <=> ht_vector_clear x y`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    X86_STEPS_TAC HT_SHEET_EXEC [19] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_probe_after;ht_input]]);;

(* One scalar step assuming the complete loop on shorter inputs.
   The branch after a non-LF skip returns to the probe at offset 81. *)
let HT_SHEET_BYTE = prove
 (`!bs. (!t:byte list. LENGTH t < LENGTH bs ==> !m a b p n pc.
    LENGTH p + LENGTH t <= n /\ n < 2 EXP 64 /\
    nonoverlapping (b,n) (a,LENGTH t) /\ nonoverlapping (b,n) (word pc,183)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\
           read RIP s = word(pc + ht_sheet_loop_pc m) /\ read R10 s = a /\
           read R11 s = word_add b (word(LENGTH p)) /\
           read R14 s = word(LENGTH t) /\
           ht_input s a t /\ ht_input s b p)
      (\s. read RIP s = word(pc + 79) /\
           read R11 s = word_add b (word(LENGTH (APPEND p (ht_sheet val m t)))) /\
           ht_input s b (APPEND p (ht_sheet val m t)))
      (MAYCHANGE [RIP;R10;R11;R14;RAX] ,, MAYCHANGE [ZMM0;ZMM1;ZMM2;ZMM3;ZMM4;ZMM5] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(b,n)])) ==>
   !m a b p n pc.
    LENGTH p + LENGTH bs <= n /\ n < 2 EXP 64 /\
    nonoverlapping (b,n) (a,LENGTH bs) /\ nonoverlapping (b,n) (word pc,183)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\
           read RIP s = word(pc + ht_sheet_pc m) /\ read R10 s = a /\
           read R11 s = word_add b (word(LENGTH p)) /\
           read R14 s = word(LENGTH bs) /\
           ht_input s a bs /\ ht_input s b p)
      (\s. read RIP s = word(pc + 79) /\
           read R11 s = word_add b (word(LENGTH (APPEND p (ht_sheet val m bs)))) /\
           ht_input s b (APPEND p (ht_sheet val m bs)))
      (MAYCHANGE [RIP;R10;R11;R14;RAX] ,, MAYCHANGE [ZMM0;ZMM1;ZMM2;ZMM3;ZMM4;ZMM5] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(b,n)])`,
  LIST_INDUCT_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;SOME_FLAGS] THEN STRIP_TAC THENL
   [REWRITE_TAC[ht_sheet;APPEND_NIL;ht_sheet_pc;ht_input;SOME_FLAGS] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN X86_SIM_TAC HT_SHEET_EXEC [1;2];
    ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + ht_sheet_loop_pc (ht_sheet_next m (val(h:byte)))`
    `\s. read R10 s = word_add a (word 1) /\
         read R11 s = word_add b (word(LENGTH (if ht_sheet_take m (val h) then APPEND p [h] else p))) /\
         read R14 s = word(LENGTH(t:byte list)) /\
         ht_input s (word_add a (word 1)) t /\
         ht_input s b (if ht_sheet_take m (val h) then APPEND p [h] else p)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE [RIP;R10;R11;R14;RAX] ,, MAYCHANGE [CF;PF;AF;ZF;SF;OF] ,,
                MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(b,n)]` THEN
    CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC;ALL_TAC] THEN
    MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_SHEET_STEP) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (fun th -> MP_TAC (MATCH_MP (REWRITE_RULE[LENGTH] (SPEC `t:byte list` th)) (ARITH_RULE `LENGTH(t:byte list) < SUC (LENGTH t)`))) THEN
  DISCH_THEN (MP_TAC o SPECL [`ht_sheet_next m (val(h:byte))`;`word_add a (word 1):int64`;
    `b:int64`;`if ht_sheet_take m (val h) then APPEND p [h:byte] else p`;`n:num`;`pc:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ASM_ARITH_TAC;
      NONOVERLAPPING_TAC];
    REWRITE_TAC[ht_sheet;LET_DEF;LET_END_DEF] THEN COND_CASES_TAC THEN
    REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;SOME_FLAGS]]);;

let HT_SHEET_ZERO = prove
 (`!bs:byte list. !m. ~(m = 2) /\ ~(m = 1) ==> ht_sheet val m bs = ht_sheet val 0 bs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_sheet;ht_sheet_take;ht_sheet_next;LET_DEF;LET_END_DEF;ARITH] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SHEET_LOOP = prove
 (`!bs m a b p n pc.
    LENGTH p + LENGTH bs <= n /\ n < 2 EXP 64 /\
    nonoverlapping (b,n) (a,LENGTH bs) /\ nonoverlapping (b,n) (word pc,183)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\
           read RIP s = word(pc + ht_sheet_loop_pc m) /\ read R10 s = a /\
           read R11 s = word_add b (word(LENGTH p)) /\
           read R14 s = word(LENGTH bs) /\
           ht_input s a bs /\ ht_input s b p)
      (\s. read RIP s = word(pc + 79) /\
           read R11 s = word_add b (word(LENGTH (APPEND p (ht_sheet val m bs)))) /\
           ht_input s b (APPEND p (ht_sheet val m bs)))
      (MAYCHANGE [RIP;R10;R11;R14;RAX] ,, MAYCHANGE [ZMM0;ZMM1;ZMM2;ZMM3;ZMM4;ZMM5] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(b,n)])`,
  GEN_TAC THEN WF_INDUCT_TAC `LENGTH(bs:byte list)` THEN
  FIRST_ASSUM (fun h -> ASSUME_TAC(MATCH_MP (SPEC `bs:byte list` HT_SHEET_BYTE) h)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = 2` THENL
   [FIRST_X_ASSUM (MP_TAC o SPECL [`m:num`;`a:int64`;`b:int64`;`p:byte list`;`n:num`;`pc:num`]) THEN
    ASM_REWRITE_TAC[ht_sheet_pc;ht_sheet_loop_pc];ALL_TAC] THEN
  ASM_CASES_TAC `m = 1` THENL
   [FIRST_X_ASSUM (MP_TAC o SPECL [`m:num`;`a:int64`;`b:int64`;`p:byte list`;`n:num`;`pc:num`]) THEN
    ASM_REWRITE_TAC[ht_sheet_pc;ht_sheet_loop_pc];ALL_TAC] THEN
  ASM_SIMP_TAC[ht_sheet_loop_pc;HT_SHEET_ZERO;SOME_FLAGS] THEN
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
  EXISTS_TAC `\s. ht_probe_after pc a bs s /\ read R11 s = word_add b (word(LENGTH p)) /\ ht_input s b p` THEN
  CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`a:int64`;`bs:byte list`;`pc:num`] HT_SHEET_PROBE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    REWRITE_TAC[SOME_FLAGS;ht_input] THEN
    ENSURES_SUBLEMMA_TAC (MATCH_MP bytes_loaded_update (fst HT_SHEET_EXEC)) "s0" "s1" THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ensures;ht_probe_after] THEN GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o SPECL [`0`;`a:int64`;`b:int64`;`p:byte list`;`n:num`;`pc:num`]) THEN
    ASM_REWRITE_TAC[ensures;ht_sheet_pc;ARITH;SOME_FLAGS] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (MP_TAC o SPEC `t:byte list`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    DISCH_THEN (MP_TAC o SPECL [`0`;`word_add a (word 16):int64`;`b:int64`;`p:byte list`;`n:num`;`pc:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;NONOVERLAPPING_TAC];
      REWRITE_TAC[ensures;ht_sheet_loop_pc;ARITH;SOME_FLAGS] THEN
      DISCH_THEN (MP_TAC o SPEC `s:x86state`) THEN ASM_REWRITE_TAC[]]]);;

let HT_SHEET_CODE = prove
 (`!bs a b f pc.
    LENGTH bs < 2 EXP 64 /\
    nonoverlapping (b,LENGTH bs) (a,LENGTH bs) /\
    nonoverlapping (b,LENGTH bs) (word pc,183) /\
    nonoverlapping (b,LENGTH bs) (word_add f (word 32),8) /\
    nonoverlapping (b,LENGTH bs) (word_add f (word 40),8) /\
    nonoverlapping (word_add f (word 40),8) (word pc,183)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sheet_mc /\ read RIP s = word pc /\
           read RBX s = a /\ read RDI s = f /\ read R14 s = word(LENGTH bs) /\
           read (memory :> bytes64 (word_add f (word 32))) s = b /\ ht_input s a bs)
      (\s. read RIP s = word(pc + 183) /\
           read (memory :> bytes64 (word_add f (word 40))) s = word(LENGTH (ht_sheet val 2 bs)) /\
           ht_input s b (ht_sheet val 2 bs))
      (MAYCHANGE [RIP;R10;R11;R14;RAX] ,, MAYCHANGE [ZMM0;ZMM1;ZMM2;ZMM3;ZMM4;ZMM5] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(b,LENGTH bs)] ,, MAYCHANGE [memory :> bytes64 (word_add f (word 40))])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 7`
    `\s. read R10 s = a /\ read R11 s = b /\ read R14 s = word(LENGTH(bs:byte list)) /\
         read (memory :> bytes64 (word_add f (word 32))) s = b /\ read RDI s = f /\ ht_input s a bs` THEN
  CONJ_TAC THENL [REWRITE_TAC[ht_input] THEN X86_SIM_TAC HT_SHEET_EXEC [1;2];ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 79`
    `\s. read R11 s = word_add b (word(LENGTH (ht_sheet val 2 (bs:byte list)))) /\
         read (memory :> bytes64 (word_add f (word 32))) s = b /\ read RDI s = f /\ ht_input s b (ht_sheet val 2 bs)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`bs:byte list`;`2`;`a:int64`;`b:int64`;`[]:byte list`;`LENGTH(bs:byte list)`;`pc:num`]
            HT_SHEET_LOOP) THEN
    ASM_REWRITE_TAC[ht_sheet_loop_pc;LENGTH;APPEND;WORD_ADD_0;ARITH;ADD_CLAUSES;LE_REFL;SOME_FLAGS] THEN
    ENSURES_SUBLEMMA_TAC (MATCH_MP bytes_loaded_update (fst HT_SHEET_EXEC)) "s0" "s1" THEN
    ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded;bytes_loaded_nil] THEN ASM_REWRITE_TAC[bytes_loaded;GSYM ht_input];
    MP_TAC(ISPECL [`bs:byte list`;`val:byte->num`;`2`] HT_SHEET_LENGTH) THEN DISCH_TAC THEN
    REWRITE_TAC[ht_input] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SHEET_EXEC [1;2;3] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) x:int64 = y`]]);;
