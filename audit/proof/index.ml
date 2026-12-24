(* System V reference decoding, including the embedded magnitude loop. *)
needs "../../proof/scan_read.ml";;
let ht_index_mc = define_assert_from_elf "ht_index_mc" "../index.o"
 [0x48;0x85;0xf6;0x74;0x1f;0x4c;0x0f;0xb6;0x07;0x4a;
  0x0f;0xb6;0x84;0x02;0x00;0x01;0x00;0x00;0x48;0x85;
  0xc0;0x74;0x15;0x48;0x39;0xc1;0x72;0x08;0x48;0xff;
  0xc8;0x48;0x8d;0x56;0xff;0xc3;0x48;0xc7;0xc2;0xff;
  0xff;0xff;0xff;0xc3;0x49;0x89;0xc9;0x49;0x89;0xfa;
  0x49;0x89;0xf3;0x49;0x83;0xf8;0x2d;0x75;0x06;0x48;
  0xff;0xc7;0x48;0xff;0xce;0x31;0xc0;0x48;0x85;0xf6;
  0x74;0x72;0x48;0x0f;0xb6;0x0f;0x48;0x0f;0xb6;0x0c;
  0x0a;0x48;0x83;0xf9;0x20;0x74;0x63;0x48;0xc1;0xe0;
  0x05;0x48;0x8d;0x04;0x01;0x48;0xff;0xc7;0x48;0xff;
  0xce;0x48;0x85;0xf6;0x74;0x50;0x48;0x0f;0xb6;0x0f;
  0x48;0x0f;0xb6;0x0c;0x0a;0x48;0x83;0xf9;0x20;0x74;
  0x41;0x48;0xc1;0xe0;0x05;0x48;0x8d;0x04;0x01;0x48;
  0xff;0xc7;0x48;0xff;0xce;0x48;0x85;0xf6;0x74;0x2e;
  0x48;0x0f;0xb6;0x0f;0x48;0x0f;0xb6;0x0c;0x0a;0x48;
  0x83;0xf9;0x20;0x74;0x1f;0x49;0x89;0xc0;0x49;0xc1;
  0xe8;0x3b;0x75;0x0f;0x48;0xc1;0xe0;0x05;0x48;0x01;
  0xc8;0x48;0xff;0xc7;0x48;0xff;0xce;0xeb;0xd4;0x48;
  0xc7;0xc6;0xff;0xff;0xff;0xff;0x48;0x89;0xf2;0x4c;
  0x39;0xda;0x0f;0x83;0x5e;0xff;0xff;0xff;0x41;0x80;
  0x3a;0x2d;0x74;0x25;0x4c;0x39;0xc8;0x0f;0x83;0x4f;
  0xff;0xff;0xff;0x49;0x29;0xc1;0x49;0x8d;0x41;0xff;
  0x41;0x80;0x3a;0x30;0x75;0x2f;0x49;0x8d;0x4b;0xff;
  0x48;0x39;0xca;0x0f;0x85;0x35;0xff;0xff;0xff;0xeb;
  0x20;0x48;0x85;0xc0;0x0f;0x84;0x2a;0xff;0xff;0xff;
  0x49;0x39;0xc1;0x0f;0x82;0x21;0xff;0xff;0xff;0x41;
  0x80;0x7a;0x01;0x30;0x0f;0x84;0x16;0xff;0xff;0xff;
  0x48;0xff;0xc8;0x48;0x85;0xd2;0x74;0x0d;0x49;0x29;
  0xd3;0x43;0x80;0x3c;0x1a;0x20;0x75;0x03;0x48;0xff;
  0xca;0xc3];;
let HT_INDEX_EXEC = X86_MK_EXEC_RULE ht_index_mc;;

let ht_shorts = new_definition
 `ht_shorts tbl s <=>
    !c:byte. read (memory :> bytes8
      (word_add (word_add tbl (word_zx c)) (word 256))) s =
      word(ht_short (val c))`;;

let ht_id_result = new_recursive_definition option_RECURSION
 `(ht_id_result NONE s <=> read RDX s = word 18446744073709551615) /\
  (ht_id_result (SOME (p:num#num list)) s <=>
     read RAX s = word(FST p) /\ read RDX s = word(LENGTH(SND p)))`;;

let HT_SHORT_BOUND = prove
 (`!c. ht_short c <= 10`,
  REWRITE_TAC[ht_short] THEN REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HT_SHORT_WORD = prove
 (`!c. word_zx(word(ht_short c):byte):int64 = word(ht_short c) /\
       val(word(ht_short c):int64) = ht_short c`,
  GEN_TAC THEN MP_TAC(SPEC `c:num` HT_SHORT_BOUND) THEN
  REWRITE_TAC[WORD_ZX_WORD;VAL_WORD;DIMINDEX_64;DIMINDEX_8] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `n <= 10 ==> n < 2 EXP 64 /\ n < 2 EXP 8`]);;

let HT_INDEX_EMPTY = prove
 (`!a tbl n pc sp ra.
    ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word pc /\ read RSP s = sp /\
           read (memory :> bytes64 sp) s = ra /\
           C_ARGUMENTS [a;word 0;tbl;word n] s)
      (\s. read RIP s = ra /\ read RSP s = word_add sp (word 8) /\
           ht_id_result (ht_read_index n []) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_read_index;ht_id_result;C_ARGUMENTS;
                                 SOME_FLAGS;fst HT_INDEX_EXEC] THEN
  X86_SIM_TAC HT_INDEX_EXEC (1--4));;


let HT_INDEX_LOAD_TAC =
  REWRITE_TAC[HT_INPUT_CONS;ht_input;ht_digits;ht_shorts;C_ARGUMENTS;
              SOME_FLAGS;fst HT_INDEX_EXEC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM (ASSUME_TAC o SPEC `h:byte` o check (can (find_term ((=) `ht_short`)) o concl)) THEN
  X86_STEPS_TAC HT_INDEX_EXEC [1;2] THEN
  SUBGOAL_THEN `~(val(word (SUC (LENGTH(t:byte list))):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SIMP_TAC[VAL_WORD;DIMINDEX_64] THEN
    SUBGOAL_THEN `SUC (LENGTH (t:byte list)) MOD 2 EXP 64 = SUC (LENGTH t)`
      (fun th -> REWRITE_TAC[th;NOT_SUC]) THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X86_STEPS_TAC HT_INDEX_EXEC [3] THEN
  X86_VSTEPS_TAC HT_INDEX_EXEC [4] THEN
  SUBGOAL_THEN `read RAX s4 = word(ht_short(val(h:byte)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD;WORD_ADD_ASSOC;WORD_VAL;HT_SHORT_WORD;WORD_ZX_0]; ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s4" THEN
  X86_STEPS_TAC HT_INDEX_EXEC [5;6] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HT_SHORT_WORD]);;

let HT_INDEX_SHORT = prove
 (`!h t a tbl count pc sp ra.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ count < 2 EXP 64 /\ ~(ht_short(val h) = 0)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word pc /\ read RSP s = sp /\
           read (memory :> bytes64 sp) s = ra /\
           C_ARGUMENTS [a;word(SUC(LENGTH t));tbl;word count] s /\
           ht_input s a (CONS h t) /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add sp (word 8) /\
           ht_id_result (ht_read_index count (MAP val (CONS h t))) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP;ht_read_index;NOT_CONS_NIL;HD;TL;GSYM NOT_LT] THEN
  (COND_CASES_TAC THEN REWRITE_TAC[ht_id_result;LENGTH_MAP] THEN
  HT_INDEX_LOAD_TAC THEN
  FIRST_ASSUM (fun th -> if concl th = `~(ht_short(val(h:byte)) = 0)` then
     (RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) else failwith "short") THEN
  X86_STEPS_TAC HT_INDEX_EXEC [7;8] THEN
  (SUBGOAL_THEN `val(word count:int64) = count` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]; ALL_TAC]) THEN
  FIRST_X_ASSUM (fun th -> if lhs(concl th) = `val(word count:int64)` then
    RULE_ASSUM_TAC (REWRITE_RULE[th;HT_SHORT_WORD]) else failwith "count") THEN
  FIRST_ASSUM (fun th -> if concl th = `count < ht_short(val(h:byte))` ||
                            concl th = `~(count < ht_short(val(h:byte)))` then
    RULE_ASSUM_TAC(REWRITE_RULE[th]) else failwith "range")) THENL
   [X86_STEPS_TAC HT_INDEX_EXEC [9;10] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X86_STEPS_TAC HT_INDEX_EXEC [9;10;11] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC WORD_SUB2 THEN ASM_ARITH_TAC;
      REWRITE_TAC[ADD1;WORD_ADD;GSYM WORD_ADD_ASSOC] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0]]]);;

let ht_num_bytes = new_definition
 `ht_num_bytes (h:byte) t = if val h = 45 then t else CONS h t`;;
let ht_num_ptr = new_definition
 `ht_num_ptr (h:byte) (a:int64) = if val h = 45 then word_add a (word 1) else a`;;

let ht_saved = new_definition
 `ht_saved bs a count stk ra s <=>
    read R9 s = word count /\ read R10 s = a /\ read R11 s = word(LENGTH bs) /\
    read RSP s = stk /\ read (memory :> bytes64 stk) s = ra /\ ht_input s a bs`;;

let HT_INDEX_START = prove
 (`!h t a tbl count pc stack ra.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ ht_short(val h) = 0
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(SUC(LENGTH t));tbl;word count] s /\
           ht_input s a (CONS h t) /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 65) /\
           C_ARGUMENTS [ht_num_ptr h a;word(LENGTH(ht_num_bytes h t));tbl] s /\
           ht_input s (ht_num_ptr h a) (ht_num_bytes h t) /\ ht_digits tbl s /\
           ht_saved (CONS h t) a count stack ra s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_saved;LENGTH] THEN
  HT_INDEX_LOAD_TAC THEN
  FIRST_ASSUM (fun th -> if concl th = `ht_short(val(h:byte)) = 0` then
     RULE_ASSUM_TAC(REWRITE_RULE[th]) else failwith "long") THEN
  X86_STEPS_TAC HT_INDEX_EXEC (7--11) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_WORD_ZX;
                              DIMINDEX_8;DIMINDEX_64;ARITH]) THEN
  SUBGOAL_THEN `(word_zx h:int64 = word 45) <=> val(h:byte) = 45`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SIMP_TAC[GSYM VAL_EQ;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;ARITH] THEN
    CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
  ASM_CASES_TAC `val(h:byte) = 45` THENL
   [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_INDEX_EXEC [12;13] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_num_ptr;ht_num_bytes;ADD1;WORD_SUB_ADD];
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_num_ptr;ht_num_bytes;GSYM ht_input;
      HT_INPUT_CONS;LENGTH] THEN ASM_REWRITE_TAC[ht_input]]);;

let HT_CORE_BYTES = prove
 (`SUB_LIST(65,124) ht_index_mc = BUTLAST ht_scan_mc`,
  REWRITE_TAC[ht_index_mc;ht_scan_mc;BUTLAST;NOT_CONS_NIL] THEN
  CONV_TAC(LAND_CONV SUB_LIST_CONV) THEN REFL_TAC);;

let HT_INDEX_SCAN = prove
 (`!bs a tbl pc original base count stack ra.
    LENGTH bs < 2 EXP 64 - 1
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 65) /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl] s /\
           ht_input s a bs /\ ht_digits tbl s /\
           ht_saved original base count stack ra s)
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 189) /\
           ht_scan_result (MAP val bs) 0 s /\
           ht_saved original base count stack ra s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`bs:byte list`;`a:int64`;`tbl:int64`;`pc + 65`] HT_SCAN_CORE) THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC;ARITH_RULE `65+124=189`;ht_saved;ht_input;
    SOME_FLAGS;fst HT_INDEX_EXEC] THEN
  ENSURES_SUBLEMMA_TAC (MATCH_MP bytes_loaded_update (fst HT_INDEX_EXEC)) "s0" "s1" THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`s0:x86state`;`word pc:int64`;`ht_index_mc`;`65`;`124`]
                 BYTES_LOADED_SUB_LIST) THEN
    ASM_REWRITE_TAC[HT_CORE_BYTES;GSYM WORD_ADD];
    ASM_REWRITE_TAC[]]);;


let HT_INPUT_APPEND = prove
 (`!xs ys s a. ht_input s a (APPEND xs ys) <=>
     ht_input s a xs /\ ht_input s (word_add a (word (LENGTH xs))) ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;HT_INPUT_CONS;LENGTH;WORD_ADD_0] THENL
   [REWRITE_TAC[ht_input;GSYM bytes_loaded;bytes_loaded_nil];
    ASM_REWRITE_TAC[GSYM CONJ_ASSOC;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
                    ARITH_RULE `1+n=SUC n`]]);;

let ht_record = new_definition
 `ht_record bs a stk ra s <=>
    read R10 s = a /\ read R11 s = word(LENGTH bs) /\
    read RSP s = stk /\ read (memory :> bytes64 stk) s = ra /\ ht_input s a bs`;;

let HT_INDEX_SPACE = prove
 (`!bs ys a pc stack ra distance.
     LENGTH bs < 2 EXP 64 - 1 /\ (?xs. bs = APPEND xs ys)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 273) /\
           read RAX s = word distance /\ read RDX s = word(LENGTH ys) /\
           ht_record bs a stack ra s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result (SOME(distance,ht_skip (MAP val ys))) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_record;ht_id_result;ht_skip;MAP;LENGTH;NOT_CONS_NIL;
    SOME_FLAGS;fst HT_INDEX_EXEC;HD;TL] THENL
   [REWRITE_TAC[ht_input] THEN X86_SIM_TAC HT_INDEX_EXEC [1;2;3]; ALL_TAC] THEN
  SUBST_ALL_TAC (ASSUME `bs = APPEND (xs:byte list) (CONS h t)`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND;LENGTH]) THEN
  REWRITE_TAC[HT_INPUT_APPEND;HT_INPUT_CONS;ht_input;LENGTH_APPEND;LENGTH] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_INDEX_EXEC [1;2] THEN
  SUBGOAL_THEN `~(val(word (SUC (LENGTH(t:byte list))):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SIMP_TAC[VAL_WORD;DIMINDEX_64] THEN
    SUBGOAL_THEN `SUC (LENGTH (t:byte list)) MOD 2 EXP 64 = SUC (LENGTH t)`
      (fun th -> REWRITE_TAC[th;NOT_SUC]) THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X86_STEPS_TAC HT_INDEX_EXEC [3] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_ADD]) THEN
  X86_VSTEPS_TAC HT_INDEX_EXEC [4] THEN
  SUBGOAL_THEN `read ZF s4 <=> val(h:byte) = 32` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES;WORD_VAL;VAL_WORD_SUB_EQ_0] THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s4" THEN X86_STEPS_TAC HT_INDEX_EXEC [5] THEN
  ASM_CASES_TAC `val(h:byte) = 32` THENL
   [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_INDEX_EXEC [6;7] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[LENGTH_MAP;ADD1;WORD_SUB_ADD];
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_INDEX_EXEC [6] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[LENGTH_MAP;LENGTH]]);;

let HT_SCAN_BYTES_SUFFIX = prove
 (`!bs:byte list. !a. ?xs ys.
      bs = APPEND xs ys /\ SND(ht_scan (MAP val bs) a) = MAP val ys`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[MAP;ht_scan] THENL
   [MAP_EVERY EXISTS_TAC [`[]:byte list`;`[]:byte list`] THEN REWRITE_TAC[APPEND;MAP];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `32*a + ht_value(val(h:byte))`) THEN
      DISCH_THEN(X_CHOOSE_THEN `xs:byte list`
       (X_CHOOSE_THEN `ys:byte list` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`CONS (h:byte) xs`;`ys:byte list`] THEN
      REWRITE_TAC[APPEND;CONS_11] THEN ASM_MESON_TAC[];
      MAP_EVERY EXISTS_TAC [`[]:byte list`;`CONS (h:byte) t`] THEN
      REWRITE_TAC[APPEND;MAP]]]);;

let HT_MAG_PAIR = prove
 (`!xs m ys. ht_scan xs 0 = (m,ys)
       ==> ht_read_mag xs =
           if LENGTH ys < LENGTH xs /\ m < 2 EXP 64 /\
              (HD xs = 48 ==> LENGTH ys = LENGTH(TL xs))
           then SOME(m,ht_skip ys) else NONE`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `xs:num list` HT_FROM_SCAN) THEN
  REWRITE_TAC[ht_from_scan;HT_SCAN_DROP] THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HT_POS_SPEC = prove
 (`!c t count m ys.
    ~(c = 45) /\ ht_short c = 0 /\ count < 2 EXP 64 /\ m < 2 EXP 64 /\
    ht_scan (CONS c t) 0 = (m,ys)
    ==> ht_read_index count (CONS c t) =
       if ~(LENGTH ys < SUC(LENGTH t)) then NONE
       else if ~(m < count) then NONE
       else if c = 48 /\ ~(LENGTH ys = LENGTH t) then NONE
       else SOME(count-1-m,ht_skip ys)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP HT_MAG_PAIR th;ht_read_index]) THEN
  ASM_REWRITE_TAC[HD;TL;LENGTH;GSYM NOT_LT;NOT_CONS_NIL] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_adjust]) THEN ASM_MESON_TAC[]);;


let HT_NONZERO_SHORTER = prove
 (`!xs m ys. ht_scan xs 0 = (m,ys) /\ ~(m = 0)
     ==> ~(xs = []) /\ LENGTH ys < LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_scan;NOT_CONS_NIL;PAIR_EQ] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[PAIR_EQ] THENL
   [STRIP_TAC; MESON_TAC[]] THEN
  MP_TAC(SPECL [`t:num list`;`32*0+ht_value h`] HT_SCAN) THEN
  ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let HT_NONZERO_DIGITS = prove
 (`!xs m ys. ht_scan xs 0 = (m,ys) /\ ~(m = 0)
     ==> ~(xs = []) /\ LENGTH ys < LENGTH xs /\
         (HD xs = 48 ==> ~(LENGTH ys = LENGTH(TL xs)))`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:num list` list_CASES) THENL
   [REWRITE_TAC[ht_scan;PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP HT_NONZERO_SHORTER th) THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[HD;TL] THEN
  ONCE_REWRITE_TAC[TAUT `(p ==> q ==> r) <=> (q ==> p ==> r)`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ht_scan;ht_digit;ht_value] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN (MP_TAC o MATCH_MP HT_NONZERO_SHORTER) THEN ARITH_TAC);;

let HT_NEG_SPEC = prove
 (`!t count m ys.
    count < 2 EXP 64 /\ m < 2 EXP 64 /\ ht_scan t 0 = (m,ys)
    ==> ht_read_index count (CONS 45 t) =
       if m = 0 then NONE
       else if count < m then NONE
       else if HD t = 48 then NONE
       else SOME(m-1,ht_skip ys)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP HT_MAG_PAIR th;ht_read_index;HD;TL]) THEN
  ASM_REWRITE_TAC[HD;TL;GSYM NOT_LT;NOT_CONS_NIL;
    CONV_RULE NUM_REDUCE_CONV (REWRITE_CONV[ht_short] `ht_short 45`)] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_adjust];ALL_TAC] THEN
  MP_TAC(SPECL [`t:num list`;`m:num`;`ys:num list`] HT_NONZERO_DIGITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `HD(t:num list) = 48` THEN ASM_SIMP_TAC[ht_adjust] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_adjust] THEN ASM_MESON_TAC[]);;

let HT_INDEX_OVER_SPEC = prove
 (`!h t count.
    ht_short(val h) = 0 /\ count < 2 EXP 64 /\
    ~(FST(ht_scan (MAP val (ht_num_bytes h t)) 0) < 2 EXP 64)
    ==> ht_read_index count (MAP val (CONS h t)) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_num_bytes] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MAP] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_read_index;NOT_CONS_NIL;HD;TL;GSYM NOT_LT;
                  GSYM HT_FROM_SCAN;ht_from_scan;ht_adjust]);;


let HT_VAL_TAC nums =
  MAP_EVERY (fun num ->
    let tm = subst [num,`k:num`] `val(word k:int64) = k` in
    SUBGOAL_THEN tm (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC]) nums;;

let HT_BRANCH_TAC tm =
  FIRST_ASSUM (fun th -> if concl th = tm || concl th = mk_neg tm then
    (RULE_ASSUM_TAC(REWRITE_RULE[GSYM NOT_LT;th]) THEN ASSUME_TAC th)
    else failwith "branch");;

let HT_INDEX_TOO_LONG = prove
 (`!bs a pc stack ra left.
    LENGTH bs < 2 EXP 64 - 1 /\ left < 2 EXP 64 /\ ~(left < LENGTH bs)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 189) /\ read RDX s = word left /\
           ht_record bs a stack ra s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result NONE s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_record;ht_input;ht_id_result;
    SOME_FLAGS;fst HT_INDEX_EXEC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_INDEX_EXEC [1;2] THEN
  HT_VAL_TAC [`left:num`;`LENGTH(bs:byte list)`] THEN
  HT_BRANCH_TAC `left < LENGTH(bs:byte list)` THEN
  X86_STEPS_TAC HT_INDEX_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[]);;

let HT_INDEX_LIVE = prove
 (`!h t a pc stack ra left count m.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ left < SUC(LENGTH t)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 189) /\ read RAX s = word m /\
           read RDX s = word left /\ ht_saved (CONS h t) a count stack ra s)
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + (if val h = 45 then 241 else 204)) /\
           read RAX s = word m /\ read RDX s = word left /\
           ht_saved (CONS h t) a count stack ra s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_saved;HT_INPUT_CONS;ht_input;LENGTH;
    SOME_FLAGS;fst HT_INDEX_EXEC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_INDEX_EXEC [1;2] THEN
  HT_VAL_TAC [`left:num`;`SUC(LENGTH(t:byte list))`] THEN
  HT_BRANCH_TAC `left < SUC(LENGTH(t:byte list))` THEN
  X86_STEPS_TAC HT_INDEX_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  CONV_TAC WORD_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;


let HT_POS_CHECK_TAC =
  REWRITE_TAC[ht_saved;ht_record;HT_INPUT_CONS;ht_input;LENGTH;
    SOME_FLAGS;fst HT_INDEX_EXEC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_INDEX_EXEC [1;2] THEN
  HT_VAL_TAC [`m:num`;`count:num`] THEN HT_BRANCH_TAC `m < count`;;

let HT_POS_ZERO_TAC =
  X86_STEPS_TAC HT_INDEX_EXEC (3--6) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;WORD_REDUCE_CONV `val(word 48:byte)`]) THEN
  HT_BRANCH_TAC `val(h:byte) = 48`;;

let HT_POS_WIDTH_TAC =
  X86_STEPS_TAC HT_INDEX_EXEC (7--9) THEN
  SUBGOAL_THEN
   `word_add (word(SUC(LENGTH(t:byte list)))) (word 18446744073709551615):int64 =
    word(LENGTH t)` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;VAL_WORD_SUB_EQ_0;VAL_EQ])) THENL
   [REWRITE_TAC[ADD1;WORD_ADD;GSYM WORD_ADD_ASSOC] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(word left:int64 = word(LENGTH(t:byte list))) <=> left = LENGTH t`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    SUBGOAL_THEN `left < 2 EXP 64 /\ LENGTH(t:byte list) < 2 EXP 64`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT]];
    ALL_TAC] THEN HT_BRANCH_TAC `left = LENGTH(t:byte list)`;;

let HT_POS_BAD = prove
 (`!h t a pc stack ra left count m.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ left < SUC(LENGTH t) /\
    count < 2 EXP 64 /\ m < 2 EXP 64 /\
    (~(m < count) \/ (val h = 48 /\ ~(left = LENGTH t)))
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 204) /\ read RAX s = word m /\
           read RDX s = word left /\ ht_saved (CONS h t) a count stack ra s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result NONE s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `m < count` THEN
  ASM_REWRITE_TAC[ht_id_result] THEN STRIP_TAC THENL
   [HT_POS_CHECK_TAC THEN HT_POS_ZERO_TAC THEN HT_POS_WIDTH_TAC THEN
    X86_STEPS_TAC HT_INDEX_EXEC [10;11];
    HT_POS_CHECK_TAC THEN X86_STEPS_TAC HT_INDEX_EXEC [3;4]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;


let HT_DISTANCE_WORD = prove
 (`!count m. m < count ==>
    word_add (word_sub (word count) (word m)) (word 18446744073709551615):int64 =
    word (count-1-m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `count = (count-1-m) + 1 + m`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[ADD_ASSOC;WORD_SUB_ADD] THEN REWRITE_TAC[WORD_ADD;GSYM WORD_ADD_ASSOC] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0]]);;

let HT_POS_GOOD = prove
 (`!h t a pc stack ra left count m.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ left < SUC(LENGTH t) /\
    count < 2 EXP 64 /\ m < 2 EXP 64 /\ m < count /\
    (val h = 48 ==> left = LENGTH t)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 204) /\ read RAX s = word m /\
           read RDX s = word left /\ ht_saved (CONS h t) a count stack ra s)
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 273) /\
           read RAX s = word(count-1-m) /\ read RDX s = word left /\
           ht_record (CONS h t) a stack ra s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN HT_POS_CHECK_TAC THEN
  ASM_CASES_TAC `val(h:byte) = 48` THENL
   [HT_POS_ZERO_TAC THEN HT_POS_WIDTH_TAC THEN X86_STEPS_TAC HT_INDEX_EXEC [10];
    HT_POS_ZERO_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[HT_DISTANCE_WORD]);;


let HT_NEG_CHECK_TAC =
  REWRITE_TAC[ht_saved;ht_record;HT_INPUT_CONS;ht_input;LENGTH;
    SOME_FLAGS;fst HT_INDEX_EXEC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_INDEX_EXEC [1;2] THEN
  HT_VAL_TAC [`m:num`] THEN HT_BRANCH_TAC `m = 0`;;

let HT_NEG_RANGE_TAC =
  X86_STEPS_TAC HT_INDEX_EXEC [3;4] THEN
  HT_VAL_TAC [`m:num`;`count:num`] THEN HT_BRANCH_TAC `count < m`;;

let HT_NEG_ZERO_TAC =
  X86_STEPS_TAC HT_INDEX_EXEC [5;6] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;WORD_REDUCE_CONV `val(word 48:byte)`]) THEN
  HT_BRANCH_TAC `val(k:byte) = 48`;;

let HT_NEG_BAD = prove
 (`!h t a pc stack ra left count m.
    count < 2 EXP 64 /\ m < 2 EXP 64 /\
    (m = 0 \/ count < m \/ (~(t = []) /\ val(HD t) = 48))
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 241) /\ read RAX s = word m /\
           read RDX s = word left /\ ht_saved (CONS h t) a count stack ra s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result NONE s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_id_result] THEN
  ASM_CASES_TAC `m = 0` THENL
   [DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    HT_NEG_CHECK_TAC THEN X86_STEPS_TAC HT_INDEX_EXEC [3;4];
    ASM_CASES_TAC `count < m` THENL
     [DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
      HT_NEG_CHECK_TAC THEN HT_NEG_RANGE_TAC THEN X86_STEPS_TAC HT_INDEX_EXEC [5;6];
      MP_TAC(ISPEC `t:byte list` list_CASES) THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `k:byte` (X_CHOOSE_THEN `ts:byte list` SUBST1_TAC))) THEN
      ASM_REWRITE_TAC[NOT_CONS_NIL;HD] THEN STRIP_TAC THEN
      HT_NEG_CHECK_TAC THEN HT_NEG_RANGE_TAC THEN HT_NEG_ZERO_TAC THEN
      X86_STEPS_TAC HT_INDEX_EXEC [7;8]]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_NEG_GOOD = prove
 (`!h k ts a pc stack ra left count m.
    count < 2 EXP 64 /\ m < 2 EXP 64 /\ ~(m = 0) /\ ~(count < m) /\ ~(val k = 48)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 241) /\ read RAX s = word m /\
           read RDX s = word left /\ ht_saved (CONS h (CONS k ts)) a count stack ra s)
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 273) /\
           read RAX s = word(m-1) /\ read RDX s = word left /\
           ht_record (CONS h (CONS k ts)) a stack ra s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN HT_NEG_CHECK_TAC THEN HT_NEG_RANGE_TAC THEN
  HT_NEG_ZERO_TAC THEN X86_STEPS_TAC HT_INDEX_EXEC [7] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC WORD_SUB2 THEN ASM_ARITH_TAC);;


let ht_trail = new_definition
 `ht_trail (bs:byte list) ys <=> ?xs. bs = APPEND xs ys`;;

let HT_TO_SPACE_TAC distance step =
  REWRITE_TAC[SOME_FLAGS] THEN ENSURES_SEQUENCE_TAC `pc + 273`
   (subst [distance,`d:num`]
    `\s. read RAX s = word d /\ read RDX s = word(LENGTH(ys:byte list)) /\
         ht_record (CONS h t) a stack ra s`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] step) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_INDEX_SPACE) THEN ASM_REWRITE_TAC[LENGTH;GSYM ht_trail] THEN ASM_MESON_TAC[]];;

let HT_INDEX_POS = prove
 (`!h t a pc stack ra ys count m.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ LENGTH ys < SUC(LENGTH t) /\
    count < 2 EXP 64 /\ m < 2 EXP 64 /\ ht_short(val h) = 0 /\ ~(val h = 45) /\
    ht_scan (CONS (val h) (MAP val t)) 0 = (m,MAP val ys) /\
    ht_trail (CONS h t) ys
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 204) /\ read RAX s = word m /\
           read RDX s = word(LENGTH ys) /\ ht_saved (CONS h t) a count stack ra s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result (ht_read_index count (MAP val (CONS h t))) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`val(h:byte)`;`MAP val (t:byte list)`;`count:num`;`m:num`;
                `MAP val (ys:byte list)`] HT_POS_SPEC) THEN
  ASM_REWRITE_TAC[MAP;LENGTH_MAP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `m < count` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THENL
     [MATCH_MP_TAC HT_POS_BAD THEN ASM_REWRITE_TAC[];
      HT_TO_SPACE_TAC `count-1-m` HT_POS_GOOD];
    MATCH_MP_TAC HT_POS_BAD THEN ASM_REWRITE_TAC[]]);;

let HT_NEG_GOOD_T = prove
 (`!h t a pc stack ra left count m.
    count < 2 EXP 64 /\ m < 2 EXP 64 /\ ~(m = 0) /\ ~(count < m) /\
    ~(t = []) /\ ~(HD(MAP val t) = 48)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 241) /\ read RAX s = word m /\
           read RDX s = word left /\ ht_saved (CONS h t) a count stack ra s)
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 273) /\
           read RAX s = word(m-1) /\ read RDX s = word left /\
           ht_record (CONS h t) a stack ra s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL;HD;MAP] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_NEG_GOOD THEN ASM_REWRITE_TAC[]);;

let HT_INDEX_NEG = prove
 (`!h t a pc stack ra ys count m.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ count < 2 EXP 64 /\ m < 2 EXP 64 /\ val h = 45 /\
    ht_scan (MAP val t) 0 = (m,MAP val ys) /\ ht_trail (CONS h t) ys
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 241) /\ read RAX s = word m /\
           read RDX s = word(LENGTH ys) /\ ht_saved (CONS h t) a count stack ra s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result (ht_read_index count (MAP val (CONS h t))) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`MAP val (t:byte list)`;`count:num`;`m:num`;
                `MAP val (ys:byte list)`] HT_NEG_SPEC) THEN
  ASM_REWRITE_TAC[MAP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC HT_NEG_BAD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_CASES_TAC `count < m` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC HT_NEG_BAD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  SUBGOAL_THEN `~(t:byte list = []) /\ HD(MAP val t) = val(HD t)`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(prove
     (`!t:byte list. ~(MAP val t = []) ==> ~(t = []) /\ HD(MAP val t) = val(HD t)`,
      LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL;HD;MAP])) THEN
    MP_TAC(SPECL [`MAP val (t:byte list)`;`m:num`;`MAP val (ys:byte list)`] HT_NONZERO_SHORTER) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC HT_NEG_BAD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[];
    HT_TO_SPACE_TAC `m-1` HT_NEG_GOOD_T]);;


let HT_NO_TOKEN = prove
 (`!h t count m ys.
    ~(LENGTH ys < SUC(LENGTH t)) /\ ht_short(val h) = 0 /\ count < 2 EXP 64 /\
    ht_scan (MAP val (ht_num_bytes h t)) 0 = (m,MAP val (ys:byte list))
    ==> ht_read_index count (MAP val (CONS h t)) = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`MAP val (ht_num_bytes h t)`;`m:num`;`MAP val (ys:byte list)`] HT_MAG_PAIR) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN
  SUBGOAL_THEN `~(LENGTH(ys:byte list) < LENGTH(ht_num_bytes h t))` ASSUME_TAC THENL
   [REWRITE_TAC[ht_num_bytes] THEN COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_read_index;MAP;HD;TL;NOT_CONS_NIL;GSYM NOT_LT] THEN
  REWRITE_TAC[ht_num_bytes] THEN COND_CASES_TAC THEN
  REWRITE_TAC[MAP] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ht_adjust]);;

let HT_INDEX_REJECT_TAC left =
  ENSURES_PRECONDITION_TAC
    (subst [left,`r:num`] `\s. bytes_loaded s (word pc) ht_index_mc /\
       read RIP s = word(pc + 189) /\ read RDX s = word r /\
       ht_record (CONS h t) a stack ra s`) THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_record;ht_saved] THEN MESON_TAC[];
    MATCH_MP_TAC HT_INDEX_TOO_LONG THEN REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC];;

let HT_INDEX_PAIR = prove
 (`!h t a pc stack ra ys count m.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ count < 2 EXP 64 /\ m < 2 EXP 64 /\
    ht_short(val h) = 0 /\ ht_trail (CONS h t) ys /\
    ht_scan (MAP val (ht_num_bytes h t)) 0 = (m,MAP val ys)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 189) /\ read RAX s = word m /\
           read RDX s = word(LENGTH ys) /\ ht_saved (CONS h t) a count stack ra s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result (ht_read_index count (MAP val (CONS h t))) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `LENGTH(ys:byte list) < SUC(LENGTH(t:byte list))` THENL
   [ALL_TAC;
    SUBGOAL_THEN `LENGTH(ys:byte list) <= SUC(LENGTH(t:byte list))` ASSUME_TAC THENL
     [UNDISCH_TAC `ht_trail (CONS (h:byte) t) ys` THEN REWRITE_TAC[ht_trail] THEN
      DISCH_THEN(CHOOSE_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`)) THEN
      REWRITE_TAC[LENGTH;LENGTH_APPEND] THEN ARITH_TAC;ALL_TAC] THEN
    MP_TAC(SPECL [`h:byte`;`t:byte list`;`count:num`;`m:num`;`ys:byte list`] HT_NO_TOKEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    HT_INDEX_REJECT_TAC `LENGTH(ys:byte list)`] THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + (if val(h:byte) = 45 then 241 else 204)`
    `\s. read RAX s = word m /\ read RDX s = word(LENGTH(ys:byte list)) /\
         ht_saved (CONS h t) a count stack ra s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_INDEX_LIVE) THEN ASM_REWRITE_TAC[];
    COND_CASES_TAC THENL
     [MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_INDEX_NEG);
      MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_INDEX_POS)] THEN
    UNDISCH_TAC `ht_scan (MAP val (ht_num_bytes h t)) 0 = (m,MAP val (ys:byte list))` THEN
    ASM_REWRITE_TAC[ht_num_bytes;MAP]]);;


let HT_MAG_SUFFIX = prove
 (`!h t. ?m ys. ht_scan (MAP val (ht_num_bytes h t)) 0 = (m,MAP val ys) /\
                ht_trail (CONS h t) ys`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`ht_num_bytes h t`;`0`] HT_SCAN_BYTES_SUFFIX) THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:byte list`
    (X_CHOOSE_THEN `ys:byte list` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`FST(ht_scan (MAP val (ht_num_bytes h t)) 0)`;`ys:byte list`] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[PAIR]; ALL_TAC] THEN
  UNDISCH_TAC `ht_num_bytes h t = APPEND xs ys` THEN
  REWRITE_TAC[ht_num_bytes;ht_trail] THEN COND_CASES_TAC THEN DISCH_TAC THENL
   [EXISTS_TAC `CONS (h:byte) xs` THEN ASM_REWRITE_TAC[APPEND];
    EXISTS_TAC `xs:byte list` THEN ASM_REWRITE_TAC[]]);;

let HT_INDEX_POST = prove
 (`!h t a count pc stack ra.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ count < 2 EXP 64 /\ ht_short(val h) = 0
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word(pc + 189) /\
           ht_scan_result (MAP val (ht_num_bytes h t)) 0 s /\
           ht_saved (CONS h t) a count stack ra s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result (ht_read_index count (MAP val (CONS h t))) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`h:byte`;`t:byte list`] HT_MAG_SUFFIX) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `ys:byte list` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `m < 2 EXP 64` THENL
   [ASM_REWRITE_TAC[ht_scan_result;LENGTH_MAP;GSYM CONJ_ASSOC] THEN
    MATCH_MP_TAC HT_INDEX_PAIR THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`h:byte`;`t:byte list`;`count:num`] HT_INDEX_OVER_SPEC) THEN
    ASM_REWRITE_TAC[ht_scan_result] THEN DISCH_THEN SUBST1_TAC THEN
    HT_INDEX_REJECT_TAC `18446744073709551615`]);;


let HT_INDEX_NUMBER = prove
 (`!h t a tbl count pc stack ra.
    SUC(LENGTH t) < 2 EXP 64 - 1 /\ count < 2 EXP 64 /\ ht_short(val h) = 0
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(SUC(LENGTH t));tbl;word count] s /\
           ht_input s a (CONS h t) /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result (ht_read_index count (MAP val (CONS h t))) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 65`
    `\s. C_ARGUMENTS [ht_num_ptr h a;word(LENGTH(ht_num_bytes h t));tbl] s /\
         ht_input s (ht_num_ptr h a) (ht_num_bytes h t) /\ ht_digits tbl s /\
         ht_saved (CONS h t) a count stack ra s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_INDEX_START) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 189`
    `\s. ht_scan_result (MAP val (ht_num_bytes h t)) 0 s /\
         ht_saved (CONS h t) a count stack ra s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_INDEX_SCAN) THEN
    REWRITE_TAC[ht_num_bytes] THEN COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_INDEX_POST) THEN ASM_REWRITE_TAC[]]);;

let HT_INDEX_SUBROUTINE = prove
 (`!bs a tbl count pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ count < 2 EXP 64
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word count] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result (ht_read_index count (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[MAP] THEN
    ENSURES_PRECONDITION_TAC
     `\s. bytes_loaded s (word pc) ht_index_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [a;word 0;tbl;word count] s` THEN
    BETA_TAC THEN REWRITE_TAC[HT_INDEX_EMPTY] THEN MESON_TAC[];
    ASM_CASES_TAC `ht_short(val(h:byte)) = 0` THENL
     [MATCH_MP_TAC HT_INDEX_NUMBER THEN ASM_REWRITE_TAC[];
      ENSURES_PRECONDITION_TAC
       `\s. bytes_loaded s (word pc) ht_index_mc /\
            read RIP s = word pc /\ read RSP s = stack /\
            read (memory :> bytes64 stack) s = ra /\
            C_ARGUMENTS [a;word(SUC(LENGTH t));tbl;word count] s /\
            ht_input s a (CONS h t) /\ ht_shorts tbl s` THEN
      BETA_TAC THEN CONJ_TAC THENL
       [MESON_TAC[];MATCH_MP_TAC HT_INDEX_SHORT THEN ASM_REWRITE_TAC[]]]]);;

let ht_check_shorts file =
  let ic = open_in_bin file in
  if in_channel_length ic <> 256 then failwith "shortcut table length";
  for i = 0 to 255 do
    let x = mk_small_numeral i and c = mk_small_numeral(input_byte ic) in
    let statement = mk_eq(mk_comb(`ht_short`,x),c) in
    ignore(prove(statement, REWRITE_TAC[ht_short] THEN CONV_TAC NUM_REDUCE_CONV))
  done;
  close_in ic;;
