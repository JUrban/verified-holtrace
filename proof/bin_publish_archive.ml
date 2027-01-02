(* The prior database remains a subset of the new one. The new
   sequent requires a checked inference over the prior database. *)
needs "../../proof/bin_publish_write.ml";;

let ht_pub_m = new_definition
 `ht_pub_m m (ar:int32) = if ar = word 0 then m+1 else m`;;
let ht_pub_q = new_definition
 `ht_pub_q q (ar:int32) = if ar = word 0 then q else q+1`;;

let ht_pub_db = new_definition
 `ht_pub_db db g ids l r h p <=>
    h = ht_bh_forms g ids /\ p = ht_bt_sentence g l r \/ db h p`;;

let HT_PUB_FRESH = prove
 (`!m q z ar l r h.
    ht_bin_bounds 0 m q /\ val z = (if ar = word 0 then m else q) /\ ht_pub_ready z ar l r h
    ==> ht_bin_fresh 0 m q z (ht_pub_m m ar) (ht_pub_q q ar) /\
        (ht_bin_pers z ==> ht_bt_perm l r h)`,
  REWRITE_TAC[ht_pub_ready;ht_bin_fresh;ht_bin_bounds;ht_pub_m;ht_pub_q;ht_bin_pers] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_PUB_HISTORY = prove
 (`!axs es db g ids l r.
    ht_fast_history axs es db /\ ht_fast_infer axs es db (ht_bh_forms g ids) (ht_bt_sentence g l r)
    ==> ht_fast_history axs es (ht_pub_db db g ids l r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_pub_db db g ids l r = (\h p. h = ht_bh_forms g ids /\ p = ht_bt_sentence g l r \/ db h p)`
   SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM;ht_pub_db];ALL_TAC] THEN
  MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC_ALL ht_fast_history_RULES))) THEN
  ASM_REWRITE_TAC[HT_BH_FORMS]);;

let HT_PUB_OLD = prove
 (`!kt z s t i l r h.
    ~(i = z) /\ val z < 134217728 /\ val i < 134217728 /\
    ht_bin_preserve [(ht_bin_slot kt z 0,16)] s t /\ ht_bt_rows kt s i l r h
    ==> ht_bt_rows kt t i l r h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(i:int32) + 1 <= val(z:int32) \/ val z + 1 <= val i`
    DISJ_CASES_TAC THENL
   [REWRITE_TAC[ARITH_RULE `a+1 <= b \/ b+1 <= a <=> ~(a = b)`;VAL_EQ] THEN
    ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC] THEN
  (SUBGOAL_THEN `ALLPAIRS nonoverlapping
    [(ht_bin_slot kt i 0,4);(ht_bin_slot kt i 4,4);(ht_bin_slot kt i 8,4)] [(ht_bin_slot kt z 0,16)]`
    MP_TAC THENL
   [REWRITE_TAC[ALLPAIRS;ALL;ht_bin_slot] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    REWRITE_TAC[ALLPAIRS] THEN STRIP_TAC]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bt_rows]) THEN ASM_SIMP_TAC[ht_bt_rows]);;

let HT_PUB_INSERT = prove
 (`!kt s t db live g sets m q z l r h ids m' q'.
    ht_bt_archive db live g sets m q (ht_bt_rows kt s) /\
    ht_bin_fresh 0 m q z m' q' /\ (ht_bin_pers z ==> ht_bt_perm l r h) /\
    ht_bin_preserve [(ht_bin_slot kt z 0,16)] s t /\ ht_bt_rows kt t z l r h /\
    ht_bt_legal live g l r /\ ht_bh_legal live g ids /\ ht_bh_at sets h ids
    ==> ht_bt_archive (ht_pub_db db g ids l r) live g sets m' q' (ht_bt_rows kt t)`,
  REWRITE_TAC[ht_bt_archive] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIN_FRESH) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:int32` THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`l:int32`;`r:int32`;`h:int32`;`ids:int32 list`] THEN
    ASM_SIMP_TAC[ht_bt_record;ht_pub_db];ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `ht_bin_live 0 m q i`))) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_PUB_OLD THEN MAP_EVERY EXISTS_TAC [`z:int32`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_BIN_LIVE;ht_bin_fresh];
    RULE_ASSUM_TAC(REWRITE_RULE[ht_bt_record]) THEN ASM_SIMP_TAC[ht_bt_record;ht_pub_db]]);;
