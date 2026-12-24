(* The ordinary handler either leaves the term store unchanged or
   appends one slot. The extension records still address the old slots. *)
needs "../../proof/outer_common.ml";;
needs "../../proof/outer_plain.ml";;

let ht_outer_flag = new_definition
 `ht_outer_flag k fresh <=> fresh /\ (k = 47 \/ 97 <= k)`;;

let HT_OUTER_OPCODE = prove
 (`!tys tms n k args. 97 <= k ==> ht_read_inference tys tms n (CONS k args) = NONE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(k = 66) /\ ~(k = 82) /\ ~(k = 85) /\ ~(k = 69) /\ ~(k = 80) /\
                ~(k = 86) /\ ~(k = 90) /\ ~(k = 70) /\ ~(k = 83) /\ ~(k = 84)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_read_inference;ht_sub_rule] THEN
  MP_TAC(ISPEC `ht_read_index n args` (cases "option")) THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_bind]);;

let ht_outer_flag_spec =
 `!k args fresh st st'. (k = 116 ==> ~fresh) /\
    ht_set_advance (CONS k args) st = SOME st' ==>
    (ht_overlay_flag (CONS k args) fresh <=> ht_outer_flag k fresh)`;;

let HT_OUTER_FLAG = prove
 (ht_outer_flag_spec,
  REWRITE_TAC[FORALL_PAIR_THM;HT_SET_ADVANCE;ht_overlay_flag;ht_outer_flag] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `97 <= k` THENL
   [ASM_CASES_TAC `ht_kind (CONS k args) = 0` THENL
     [ASM_SIMP_TAC[HT_OUTER_OPCODE;ht_bind;ARITH_EQ] THEN
      COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `ht_kind (CONS k args) = 3 ==> k = 116` MP_TAC THENL
     [REWRITE_TAC[ht_kind;HD] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]);ITAUT_TAC];
    SUBGOAL_THEN `ht_kind (CONS k args) = if k = 47 then 4 else 0` ASSUME_TAC THENL
     [REWRITE_TAC[ht_kind;HD] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `k = 47` THEN ASM_REWRITE_TAC[ARITH_EQ]]);;

let HT_OUTER_GROW = prove
 (`!line tys tms db ns pending tys' tms' db' ns' pending'.
    ht_set_advance line (tys,tms,db,ns,pending) = SOME(tys',tms',db',ns',pending')
    ==> tms' = tms \/ ?x. tms' = CONS x tms`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_SET_ADVANCE] THEN
  REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ;option_DISTINCT;PAIR_EQ] THEN MESON_TAC[]);;

let HT_OUTER_UPDATE = prove
 (`!pc ctx root pins ptr ws axs symbols nc env rest fresh k args tys tms db ns pending
    tys' tms' db' ns' pending' s.
    (k = 116 ==> ~fresh) /\
    ht_set_advance (CONS k args) (tys,tms,db,ns,pending) = SOME(tys',tms',db',ns',pending') /\
    ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest (ht_outer_flag k fresh) tms (SOME k) s ==>
    ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest
       (ht_overlay_flag (CONS k args) fresh) tms' (SOME k) s`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let step = CONJUNCT1(CONJUNCT2 h) in
    REWRITE_TAC[MATCH_MP HT_OUTER_FLAG (CONJ (CONJUNCT1 h) step)] THEN
    MP_TAC(MATCH_MP HT_OUTER_GROW step) THEN MP_TAC(CONJUNCT2(CONJUNCT2 h))) THEN
  REWRITE_TAC[ht_outer_extra;ht_outer_tag] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HT_OD_GROW]);;
