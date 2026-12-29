(* The same decoder feeds claims and the list of substitution pairs.
   Its output positions are in wire order, independent of later appends. *)
needs "../outer-proof/queue_boot.ml";;

let ht_slot_list = new_definition
 `ht_slot_list n xs = ht_many (ht_decode_slot n) (LENGTH xs) xs`;;

let HT_SLOT_LIST = prove
 (`!n xs ids. ht_slot_list n xs = SOME ids <=> ht_stream (ht_decode_slot n) ids xs`,
  GEN_TAC THEN REWRITE_TAC[ht_slot_list] THEN
  SUBGOAL_THEN `ht_decreases (ht_decode_slot n)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_decreases;HT_DECODE_SLOT;ht_abs_index] THEN MESON_TAC[HT_INDEX];
    ASM_SIMP_TAC[HT_MANY;LE_REFL]]);;

let HT_SLOT_LIST_STEP = prove
 (`!n xs x ys. ht_decode_slot n xs = SOME(x,ys) ==>
    ht_slot_list n xs = ht_bind (ht_slot_list n ys) (\ids. SOME(CONS x ids))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(xs:num list = [])` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o REWRITE_RULE[HT_DECODE_SLOT;ht_abs_index]) THEN
    MESON_TAC[HT_INDEX;LENGTH;ARITH_RULE `~(n < 0)`];ALL_TAC] THEN
  MATCH_MP_TAC (prove(`!p q:A option. (!v. p = SOME v <=> q = SOME v) ==> p = q`,
    MATCH_MP_TAC option_INDUCT THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[cases "option";option_DISTINCT])) THEN
  MATCH_MP_TAC list_INDUCT THEN
  ASM_REWRITE_TAC[HT_SLOT_LIST;ht_stream;HT_BIND;option_INJ;CONS_11;NOT_CONS_NIL;
                  PAIR_EQ;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2] THEN MESON_TAC[]);;

let ht_series_out = new_definition
 `ht_series_out n cap (ws:int64 list) xs =
    ht_bind (ht_slot_list n xs)
      (\ids. if LENGTH ws + LENGTH ids <= cap
             then SOME(APPEND (REVERSE (MAP word ids)) ws) else NONE)`;;

let HT_SERIES_END = prove
 (`!n cap ws. LENGTH ws <= cap ==> ht_series_out n cap ws [] = SOME ws`,
  REWRITE_TAC[ht_series_out;ht_slot_list;LENGTH;ht_many;ht_bind;MAP;REVERSE;APPEND;ADD_CLAUSES] THEN
  SIMP_TAC[]);;

let HT_SERIES_FULL = prove
 (`!n cap ws xs. cap <= LENGTH ws /\ ~(xs = []) ==> ht_series_out n cap ws xs = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_series_out] THEN
  MP_TAC(ISPEC `ht_slot_list n xs` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `ids:num list` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ht_bind] THEN
  SUBGOAL_THEN `~(ids:num list = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_SLOT_LIST;ht_stream];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM LENGTH_EQ_NIL]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_SERIES_BAD = prove
 (`!n cap ws xs. ~(xs = []) /\ ht_decode_slot n xs = NONE ==> ht_series_out n cap ws xs = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_slot_list n xs = NONE` ASSUME_TAC THENL
   [MP_TAC(ISPEC `ht_slot_list n xs` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC (X_CHOOSE_THEN `ids:num list` MP_TAC)) THEN
    STRUCT_CASES_TAC(ISPEC `ids:num list` list_CASES) THEN
    ASM_REWRITE_TAC[HT_SLOT_LIST;ht_stream;option_DISTINCT];
    ASM_REWRITE_TAC[ht_series_out;ht_bind]]);;

let HT_SERIES_MORE = prove
 (`!n cap ws xs x ys. ht_decode_slot n xs = SOME(x,ys) ==>
    ht_series_out n cap ws xs = ht_series_out n cap (CONS (word x) ws) ys`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP HT_SLOT_LIST_STEP) THEN
  ASM_REWRITE_TAC[ht_series_out;HT_BIND_ASSOC;ht_bind;MAP;REVERSE;APPEND_ASSOC;LENGTH;
                  ARITH_RULE `m + SUC n = SUC m + n`] THEN
  AP_TERM_TAC THEN ABS_TAC THEN REWRITE_TAC[GSYM APPEND_ASSOC;APPEND]);;
