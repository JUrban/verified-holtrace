(* The two 256-byte decoding tables are part of the linked image.
   The final three bytes name the initial type operator. *)
needs "../../proof/index.ml";;

let ht_start_table = new_definition
 `ht_start_table (f:num->num) = list_of_seq (\i. word(f i):byte) 256`;;

let ht_start_data = new_definition
 `ht_start_data = APPEND (ht_start_table ht_class)
                        (APPEND (ht_start_table ht_short) [word 105;word 110;word 100])`;;

let HT_START_DATA_LENGTH = prove
 (`LENGTH ht_start_data = 515`,
  REWRITE_TAC[ht_start_data;ht_start_table;LENGTH_APPEND;LENGTH_LIST_OF_SEQ;LENGTH;ARITH]);;

let HT_START_BYTE = prove
 (`!bs s a i. ht_input s a bs /\ i < LENGTH bs ==>
    read (memory :> bytes8 (word_add a (word i))) s = EL i bs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;ARITH_RULE `~(i < 0)`;HT_INPUT_CONS] THEN
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[EL;HD;TL;WORD_ADD_0;LT_SUC] THENL [MESON_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `SUC i = 1+i`;WORD_ADD;WORD_ADD_ASSOC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_START_TABLE = prove
 (`!s a f. ht_input s a (ht_start_table f) ==>
    !c:byte. read (memory :> bytes8 (word_add a (word_zx c))) s = word(f (val c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH;word_zx] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ht_start_table f`;`s:x86state`;`a:int64`;`val(c:byte)`] HT_START_BYTE) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ht_start_table;LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ]);;

let HT_START_DATA = prove
 (`!s a. bytes_loaded s a ht_start_data ==>
    ht_digits a s /\ ht_shorts a s /\
    ht_input s (word_add a (word 512)) [word 105;word 110;word 100]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytes_loaded;GSYM ht_input;ht_start_data;HT_INPUT_APPEND] THEN
  REWRITE_TAC[prove (`!f. LENGTH(ht_start_table f) = 256`,
    REWRITE_TAC[ht_start_table;LENGTH_LIST_OF_SEQ]);GSYM WORD_ADD;GSYM WORD_ADD_ASSOC;NUM_REDUCE_CONV `256+256`;ARITH] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_digits] THEN MATCH_MP_TAC HT_START_TABLE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_shorts;WORD_RULE
      `word_add (word_add a i) (word 256) = word_add (word_add a (word 256)) i`] THEN
    MATCH_MP_TAC HT_START_TABLE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;
