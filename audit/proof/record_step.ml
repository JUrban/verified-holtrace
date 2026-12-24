needs "../../proof/drain.ml";;

let HT_ADVANCE_EMPTY = prove
 (`!st. ht_advance [] st = NONE`,
  let none = prove (`!p:A option. ht_bind p (\x. NONE:B option) = NONE`,
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ht_bind]) in
  REWRITE_TAC[FORALL_PAIR_THM;ht_advance;ht_read_tyline;ht_read_tmline;ht_read_claim;
              ht_read_name;ht_read_inference;ht_bind;ht_text;MAP;NOT_CONS_NIL;none;
              COND_ID]);;

let ht_take_record = new_definition
 `ht_take_record bs =
    ht_bind (ht_take_line bs)
      (\p. if FST p = [] then NONE else SOME(HD(FST p),TL(FST p),SND p))`;;

let HT_TAKE_RECORD = prove
 (`!bs c xs rest. ht_take_record bs = SOME(c,xs,rest) <=>
    ht_take_line bs = SOME(CONS c xs,rest)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_take_record] THEN
  MP_TAC(ISPEC `ht_take_line bs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `ys:byte list` (X_CHOOSE_THEN `zs:byte list` SUBST1_TAC))) THEN
  REWRITE_TAC[ht_bind;option_DISTINCT;option_INJ;FST;SND;PAIR_EQ] THEN
  STRUCT_CASES_TAC (ISPEC `ys:byte list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL;option_DISTINCT;option_INJ;CONS_11;HD;TL;PAIR_EQ;CONJ_ASSOC]);;

let HT_RECORD_STEP = prove
 (`!bs c xs rest st goal. ht_take_record bs = SOME(c,xs,rest) ==>
    (ht_drain (LENGTH bs) bs st = SOME goal <=>
      ?st'. ht_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
            ht_drain (LENGTH rest) rest st' = SOME goal)`,
  REWRITE_TAC[HT_TAKE_RECORD] THEN SIMP_TAC[HT_DRAIN_STEP;MAP]);;

let HT_RECORD_FAIL = prove
 (`!bs st. ~(bs = []) /\ ht_take_record bs = NONE ==> ht_drain (LENGTH bs) bs st = NONE`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;ht_drain;ht_take_record;NOT_CONS_NIL] THEN
  MP_TAC(ISPEC `ht_take_line (CONS (h:byte) t)` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `ys:byte list` (X_CHOOSE_THEN `zs:byte list` SUBST1_TAC))) THEN
  REWRITE_TAC[ht_bind;FST] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MAP;HT_ADVANCE_EMPTY;ht_bind;option_DISTINCT]);;
