(* Rows store slices, not copies. The nonempty fields have no embedded
   ']' and together must account for the complete suffix of A. *)
needs "../outer-proof/dfield.ml";;

let ht_ds_rows = new_recursive_definition list_RECURSION
 `(ht_ds_rows a xs [] buf s <=> xs = []:byte list) /\
  (ht_ds_rows a xs (CONS name names) buf s <=>
    ?bs zs. xs = APPEND bs (CONS (word 93:byte) zs) /\
      ALL (\c. ~(c = word 93)) bs /\ ~(bs = []) /\ ht_symbol (MAP val bs) = SOME name /\
      read (memory :> bytes64 buf) s = a /\
      read (memory :> bytes64 (word_add buf (word 8))) s = word(LENGTH bs) /\
      ht_input s a bs /\
      ht_ds_rows (word_add a (word(SUC(LENGTH bs)))) zs names (word_add buf (word 16)) s)`;;

let HT_DS_SPLIT = prove
 (`!bs zs. ALL (\c. ~(c = word 93)) (bs:byte list)
    ==> ht_brackets (MAP val (APPEND bs (CONS (word 93) zs))) =
        CONS (MAP val bs) (ht_brackets (MAP val zs))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;APPEND;MAP;WORD_REDUCE_CONV `val(word 93:byte)`;
     ht_brackets;HD;TL] THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(h:byte) = 93)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(h:byte = word 93)` THEN REWRITE_TAC[GSYM VAL_EQ;
           WORD_REDUCE_CONV `val(word 93:byte)`];ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `zs:byte list`) THEN
  ASM_REWRITE_TAC[APPEND;MAP;WORD_REDUCE_CONV `val(word 93:byte)`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[HD;TL]);;

let HT_DS_FIELDS = prove
 (`!names a xs buf s. ht_ds_rows a xs names buf s ==>
    ht_brackets (MAP val xs) = APPEND (MAP ht_text names) [[]] /\
    ALL (\bs. ~(bs = [])) (MAP ht_text names)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ds_rows;MAP;APPEND;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_REWRITE_TAC[MAP;ht_brackets];ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`word_add a (word(SUC(LENGTH(bs:byte list)))):int64`;
    `zs:byte list`;`word_add buf (word 16):int64`;`s:x86state`]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_SYMBOL]) THEN
  MP_TAC(SPECL [`bs:byte list`;`zs:byte list`] HT_DS_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[ht_text;MAP_EQ_NIL]);;

let HT_DS_DESCRIPTOR = prove
 (`!names a xs buf s. ht_ds_rows a xs names buf s /\ 3 <= LENGTH names
     ==> ht_descriptor (CONS 93 (MAP val xs)) = SOME names`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DS_FIELDS) THEN
  ASM_REWRITE_TAC[ht_descriptor;ht_brackets;LET_DEF;LET_END_DEF;HD;TL;LENGTH;
      LENGTH_MAP;LENGTH_APPEND;LAST;LAST_APPEND;NOT_CONS_NIL;BUTLAST;BUTLAST_APPEND;
      APPEND_NIL;APPEND_EQ_NIL] THEN
  SUBGOAL_THEN `MAP (MAP ht_char) (MAP ht_text (names:string list)) = names` ASSUME_TAC THENL
   [SPEC_TAC (`names:string list`,`ns:string list`) THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[MAP;HT_TEXT];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
