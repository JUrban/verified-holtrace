(* Validate the exact eleven-byte header, including the first LF. *)
needs "../../proof/index.ml";;
needs "../../proof/line_bridge.ml";;

let ht_header_mc = define_assert_from_elf "ht_header_mc" "../header.o"
 ([0x48;0x83;0xfe;0x0b;0x72;0x29;0x48;0xb8;0x48;0x4f;0x4c;0x54;
   0x72;0x61;0x63;0x65;0x48;0x39;0x07;0x75;0x1a;0x66;0x81;0x7f;
   0x08;0x20;0x31;0x75;0x12;0x80;0x7f;0x0a;0x0a;0x75;0x0c;0x48;
   0x89;0xf0;0x48;0x83;0xe8;0x0b;0x48;0x83;0xc7;0x0b;0xc3;0x48;
   0xc7;0xc0;0xff;0xff;0xff;0xff;0xc3]);;

let HT_HEADER_EXEC = X86_MK_EXEC_RULE ht_header_mc;;

let ht_magic = new_definition
 `ht_magic:byte list = APPEND
    [word 72;word 79;word 76;word 84;word 114;word 97;word 99;word 101]
    (APPEND [word 32;word 49] [word 10])`;;

let HT_HEADER_LENGTH = prove
 (`LENGTH ht_magic = 11`,
  REWRITE_TAC[ht_magic;LENGTH_APPEND;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_HEADER_BODY = prove
 (`!bs lines. ht_read_lines (MAP val bs) = SOME lines <=>
    ?rest. bs = APPEND ht_magic rest /\ ht_lines (MAP val rest) = SOME lines`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TAKE_HEADER;HT_TAKE_LINE] THEN
  SUBGOAL_THEN `!xs:byte list. MAP val xs = ht_text "HOLTrace 1" <=>
                 xs = MAP word (ht_text "HOLTrace 1")`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `MAP word:num list->byte list`) THEN
      REWRITE_TAC[HT_BYTE_ROUNDTRIP];
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[HT_PRINT_ROUNDTRIP;HT_HEADER_OK]];ALL_TAC] THEN
  SUBGOAL_THEN `!rest. APPEND ht_magic rest =
    APPEND (MAP word (ht_text "HOLTrace 1")) (CONS (word 10) rest)`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ht_magic;ht_text;ht_ascii;MAP;APPEND] THEN CONV_TAC NUM_REDUCE_CONV;
    MESON_TAC[HT_HEADER_OK;HT_PRINT_ROUNDTRIP]]);;

let HT_INPUT_PREFIX = prove
 (`!xs bs s a. ht_input s a bs /\ LENGTH xs <= LENGTH bs ==>
     (ht_input s a xs <=> ?rest. bs = APPEND xs rest)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_input;GSYM bytes_loaded;bytes_loaded_nil;APPEND] THEN MESON_TAC[];
    GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `bs:byte list` list_CASES) THEN
    REWRITE_TAC[HT_INPUT_CONS;LENGTH;APPEND;CONS_11;ARITH_RULE `~(SUC n <= 0)`;LE_SUC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`t':byte list`;`s:x86state`;`word_add a (word 1):int64`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let HT_INPUT_MAGIC = prove
 (`!s a. ht_input s a ht_magic <=>
      read (memory :> bytes64 a) s = word 7305790164193529672 /\
      read (memory :> bytes16 (word_add a (word 8))) s = word 12576 /\
      read (memory :> bytes8 (word_add a (word 10))) s = word 10`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_magic;HT_INPUT_APPEND;LENGTH;
      GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ht_input;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES;LENGTH;num_of_bytelist;VAL_WORD;DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[bytes64;bytes16;bytes8;asword;READ_COMPONENT_COMPOSE;through;read;
              GSYM VAL_EQ;VAL_WORD;DIMINDEX_8;DIMINDEX_16;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  let bound n = GEN `pos:int64` (CONV_RULE NUM_REDUCE_CONV
    (ISPECL [`pos:int64`;mk_small_numeral n] READ_BYTES_BOUND_ALT)) in
  SIMP_TAC[MOD_LT;bound 8;bound 2;bound 1]);;

let ht_header_result = new_definition
 `ht_header_result a bs s <=>
     if ?rest. bs = APPEND ht_magic rest
     then read RAX s = word(LENGTH bs - 11) /\ read RDI s = word_add a (word 11)
     else read RAX s = word 18446744073709551615`;;

let ht_header_spec =
 `!bs a pc stack ra. LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_header_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs)] s /\ ht_input s a bs)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_header_result a bs s)
      (MAYCHANGE [RIP;RSP;RAX;RDI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_HEADER_SUBROUTINE = prove
 (ht_header_spec,
  REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS;ht_input;ht_header_result] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `val(word(LENGTH(bs:byte list)):int64) = LENGTH bs` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(bs:byte list) < 11` THENL
   [SUBGOAL_THEN `~(?rest. bs = APPEND ht_magic rest)` ASSUME_TAC THENL
     [STRIP_TAC THEN UNDISCH_TAC `LENGTH(bs:byte list) < 11` THEN
      ASM_REWRITE_TAC[LENGTH_APPEND;HT_HEADER_LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_HEADER_EXEC [1;2;3;4] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?x y z. read (memory :> bytes64 a) s0 = x /\
                read (memory :> bytes16 (word_add a (word 8))) s0 = y /\
                read (memory :> bytes8 (word_add a (word 10))) s0 = z`
    (X_CHOOSE_THEN `x:int64` (X_CHOOSE_THEN `y:int16`
      (X_CHOOSE_THEN `z:byte` STRIP_ASSUME_TAC))) THENL [MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `(?rest. bs = APPEND ht_magic rest) <=>
       x:int64 = word 7305790164193529672 /\ (y:int16) = word 12576 /\ (z:byte) = word 10`
    (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(SPECL [`ht_magic`;`bs:byte list`;`s0:x86state`;`a:int64`] HT_INPUT_PREFIX) THEN
    ASM_REWRITE_TAC[HT_HEADER_LENGTH;HT_INPUT_MAGIC;ht_input;GSYM NOT_LT] THEN MESON_TAC[];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_HEADER_EXEC [1;2;3;4] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `x:int64 = word 7305790164193529672` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC;X86_STEPS_TAC HT_HEADER_EXEC [5;6;7] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_HEADER_EXEC [5;6] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `y:int16 = word 12576` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC;X86_STEPS_TAC HT_HEADER_EXEC [7;8;9] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_HEADER_EXEC [7;8] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `z:byte = word 10` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_HEADER_EXEC (9--13);X86_STEPS_TAC HT_HEADER_EXEC (9--11)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM NOT_LT;WORD_SUB]);;
