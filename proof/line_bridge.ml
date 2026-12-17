(* The forward scanner and the total whole-file parser agree at every LF. *)
needs "../../proof/line.ml";;

let HT_BYTE_ROUNDTRIP = prove
 (`!bs:byte list. MAP word (MAP val bs) = bs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;WORD_VAL]);;

let HT_PRINT_ROUNDTRIP = prove
 (`!xs. ALL ht_print xs ==> MAP val (MAP word xs:byte list) = xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;ALL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONS_11;VAL_WORD;DIMINDEX_8] THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `ht_print h` THEN REWRITE_TAC[ht_print] THEN ARITH_TAC);;

let HT_FLAT_ROUNDTRIP = prove
 (`!lines. ALL (ALL ht_print) lines ==>
        MAP val (MAP word (ht_flat lines):byte list) = ht_flat lines`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THENL
   [REWRITE_TAC[ht_flat;ITLIST;MAP];ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[prove(`ht_flat(CONS h t) = APPEND h (CONS 10 (ht_flat t))`,
                    REWRITE_TAC[ht_flat;ITLIST]);MAP_APPEND;MAP] THEN
  ASM_SIMP_TAC[HT_PRINT_ROUNDTRIP;WORD_REDUCE_CONV `val(word 10:byte)`]);;

let HT_TAKE_LINES = prove
 (`!bs line lines.
    ht_lines (MAP val bs) = SOME(CONS line lines) <=>
    ?xs rest. ht_take_line bs = SOME(xs,rest) /\ MAP val xs = line /\
              ht_lines (MAP val rest) = SOME lines`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TAKE_LINE] THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP HT_LINES_SOUND) THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`MAP word line:byte list`;`MAP word (ht_flat lines):byte list`] THEN
    ASM_SIMP_TAC[HT_PRINT_ROUNDTRIP;HT_FLAT_ROUNDTRIP;HT_LINES_COMPLETE] THEN
    UNDISCH_TAC `ht_flat(CONS line lines) = MAP val (bs:byte list)` THEN
    DISCH_THEN(MP_TAC o AP_TERM `MAP word:num list->byte list`) THEN
    REWRITE_TAC[ht_flat;ITLIST;HT_BYTE_ROUNDTRIP;MAP_APPEND;MAP] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `xs:byte list` (X_CHOOSE_THEN `rest:byte list`
      (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
        (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[MAP_APPEND;MAP;WORD_REDUCE_CONV `val(word 10:byte)`;HT_LINE_APPEND]]);;

let HT_TAKE_HEADER = prove
 (`!bs lines. ht_read_lines (MAP val bs) = SOME lines <=>
    ?xs rest. ht_take_line bs = SOME(xs,rest) /\ MAP val xs = ht_text "HOLTrace 1" /\
              ht_lines (MAP val rest) = SOME lines`,
  REWRITE_TAC[HT_HEADER_LINES;HT_TAKE_LINES]);;
