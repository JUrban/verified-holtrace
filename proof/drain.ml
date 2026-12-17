(* Full forward streaming reference for the pure model, with the very
   header and line specifications used in the x86 subroutine proofs. *)
needs "../../proof/header.ml";;
needs "../../proof/advance.ml";;

let ht_strip = new_recursive_definition list_RECURSION
 `(ht_strip [] (bs:byte list) = SOME bs) /\
  (ht_strip (CONS c cs) bs =
    if ~(bs = []) /\ HD bs = c then ht_strip cs (TL bs) else NONE)`;;

let HT_STRIP = prove
 (`!cs bs rest. ht_strip cs bs = SOME rest <=> bs = APPEND cs rest`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_strip;APPEND;option_INJ];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `bs:byte list` list_CASES) THEN
  ASM_REWRITE_TAC[ht_strip;HT_OPTION_GUARD;option_DISTINCT;APPEND;NOT_CONS_NIL;CONS_11;HD;TL]);;

let ht_drain = new_recursive_definition num_RECURSION
 `(ht_drain 0 bs st = if bs = [] then ht_finish_state st else NONE) /\
  (ht_drain (SUC n) bs st =
    if bs = [] then ht_finish_state st
    else ht_bind (ht_take_line bs)
      (\p. ht_bind (ht_advance (MAP val (FST p)) st)
                  (\st'. ht_drain n (SND p) st')))`;;

let HT_TAKE_PROGRESS = prove
 (`!bs xs rest. ht_take_line bs = SOME(xs,rest) ==> LENGTH rest < LENGTH bs`,
  REWRITE_TAC[HT_TAKE_LINE] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC);;

let HT_NO_LINES = prove
 (`!bs:byte list. ht_lines (MAP val bs) = SOME [] <=> bs = []`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP HT_LINES_SOUND) THEN
    REWRITE_TAC[ht_flat;ITLIST] THEN MESON_TAC[MAP_EQ_NIL];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MAP;ht_lines]]);;

let HT_DRAIN = prove
 (`!n bs st goal. LENGTH bs <= n ==>
    (ht_drain n bs st = SOME goal <=>
      ?lines. ht_lines (MAP val bs) = SOME lines /\ ht_fold_lines lines st = SOME goal)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `bs:byte list = []` SUBST1_TAC THENL
     [ASM_MESON_TAC[LE;LENGTH_EQ_NIL];ALL_TAC] THEN
    REWRITE_TAC[ht_drain;MAP;ht_lines;option_INJ;UNWIND_THM1;UNWIND_THM2;ht_fold_lines];
    ALL_TAC] THEN
  ASM_CASES_TAC `bs:byte list = []` THENL
   [ASM_REWRITE_TAC[ht_drain;MAP;ht_lines;option_INJ;UNWIND_THM1;UNWIND_THM2;ht_fold_lines];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_drain;HT_BIND] THEN EQ_TAC THENL
   [REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `xs:byte list` (X_CHOOSE_THEN `rest:byte list`
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    SUBGOAL_THEN `LENGTH(rest:byte list) <= n` ASSUME_TAC THENL
     [FIRST_ASSUM (MP_TAC o MATCH_MP HT_TAKE_PROGRESS) THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `CONS (MAP val (xs:byte list)) lines` THEN
    REWRITE_TAC[HT_TAKE_LINES;ht_fold_lines;HT_BIND] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `lines:(num list)list` MP_TAC) THEN
    STRUCT_CASES_TAC (ISPEC `lines:(num list)list` list_CASES) THEN
    ASM_REWRITE_TAC[HT_NO_LINES;HT_TAKE_LINES;ht_fold_lines;HT_BIND] THEN
    STRIP_TAC THEN EXISTS_TAC `xs:byte list,rest:byte list` THEN
    SUBGOAL_THEN `LENGTH(rest:byte list) <= n` ASSUME_TAC THENL
     [FIRST_ASSUM (MP_TAC o MATCH_MP HT_TAKE_PROGRESS) THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]);;

let ht_stream_check = new_definition
 `ht_stream_check bs = ht_bind (ht_strip ht_magic bs)
    (\rest. ht_drain (LENGTH rest) rest ht_initial)`;;

let HT_STREAM_CHECK = prove
 (`!bs. ht_stream_check bs = ht_check (MAP val bs)`,
  GEN_TAC THEN MATCH_MP_TAC (MESON[cases "option"]
    `(!goal:term list#term. (w = SOME goal <=> z = SOME goal)) ==> w = z`) THEN
  SIMP_TAC[ht_stream_check;HT_FOLD_CHECK;HT_BIND;HT_STRIP;HT_DRAIN;
           LE_REFL;HT_HEADER_BODY] THEN MESON_TAC[]);;

let HT_STREAM_SOUND = prove
 (`!bs h p. ht_stream_check bs = SOME(h,p) ==> h |- p`,
  REWRITE_TAC[HT_STREAM_CHECK;HT_CHECK_SOUND]);;

let HT_DRAIN_STEP = prove
 (`!bs xs rest st goal. ht_take_line bs = SOME(xs,rest) ==>
    (ht_drain (LENGTH bs) bs st = SOME goal <=>
      ?st'. ht_advance (MAP val xs) st = SOME st' /\
            ht_drain (LENGTH rest) rest st' = SOME goal)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TAKE_PROGRESS) THEN
  MP_TAC(ISPEC `bs:byte list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `LENGTH(rest:byte list) < LENGTH ([]:byte list)` THEN REWRITE_TAC[LENGTH;LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(rest:byte list) <= LENGTH (t:byte list)` ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH(rest:byte list) < LENGTH(CONS (h:byte) t)` THEN
    REWRITE_TAC[LENGTH;LT_SUC_LE];ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH;ht_drain;NOT_CONS_NIL;ht_bind;HT_BIND] THEN
  ASM_SIMP_TAC[HT_DRAIN;LE_REFL]);;
