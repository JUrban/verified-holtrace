(* The recursion definitions use a family indexed by a tag. We
   only need the domain of the tag to be small. Every member of a
   satisfying family has the same value, by uniqueness of recursion. *)
needs "../proof/host_bits.ml";;

let HT_HOST_TEST = prove
 (`!(u:ht_cosmos) (d:B->A) p v.
    ht_emb u d /\ (!x. p (d x) = ht_bit u (x = v)) ==>
    !y. y IN ht_carrier d ==> p y = ht_bit u (y = d v)`,
  REWRITE_TAC[ht_emb;HT_CARRIER_ALL] THEN SIMP_TAC[]);;

let HT_HOST_FAMILY_EQ = prove
 (`!(u:ht_cosmos) s (d:B->A) p v f.
    ht_universe_ok u /\ ht_usmall u s /\ ht_emb u d /\
    (!x. p (d x) = ht_bit u (x = v)) /\
    f IN ht_uspace u s (ht_carrier d) ==>
    ht_uapp u (ht_uall u s) (ht_ulam u s (\k. p (ht_uapp u f k))) =
       ht_bit u (f = ht_ulam u s (\k. d v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ht_bit (u:ht_cosmos) (!k. k IN s ==> ht_uapp u f k = (d:B->A) v)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (BETA_RULE (ISPECL [`u:ht_cosmos`;`s:A->bool`;
      `\k:A. (p:A->A) (ht_uapp (u:ht_cosmos) f k)`;
      `\k:A. ht_uapp (u:ht_cosmos) f k = (d:B->A) v`] HT_UALL_TEST)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (SPECL [`u:ht_cosmos`;`d:B->A`;`p:A->A`;`v:B`]
       (REWRITE_RULE[RIGHT_IMP_FORALL_THM;IMP_IMP] HT_HOST_TEST)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_UAPP_IN THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[];
    AP_TERM_TAC THEN
    MP_TAC (SPECL [`u:ht_cosmos`;`s:A->bool`;`ht_carrier (d:B->A)`;`f:A`] HT_ETA_CODE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th ->
     GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN ASM_SIMP_TAC[HT_ULAM_EQ]]);;

let HT_HOST_FAMILY = prove
 (`!(u:ht_cosmos) s (d:B->A) p v.
    ht_universe_ok u /\ ht_usmall u s /\ ht_emb u d /\
    (!x. p (d x) = ht_bit u (x = v)) ==>
    ht_uapp u (ht_uselect u (ht_uspace u s (ht_carrier d)))
      (ht_ulam u (ht_uspace u s (ht_carrier d))
        (\f. ht_uapp u (ht_uall u s) (ht_ulam u s (\k. p (ht_uapp u f k))))) =
    ht_ulam u s (\k. d v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`s:A->bool`;`d:B->A`;`p:A->A`;`v:B`]
    HT_HOST_FAMILY_EQ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `t = ht_uspace (u:ht_cosmos) s (ht_carrier (d:B->A))` THEN
  SUBGOAL_THEN `ht_usmall (u:ht_cosmos) t /\ ht_ulam u s (\k. (d:B->A) v) IN t`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_THEN `ht_uspace (u:ht_cosmos) s (ht_carrier (d:B->A)) = t`
       (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[HT_USPACE_SMALL;HT_EMB_SMALL] THEN
    MATCH_MP_TAC HT_USPACE_IN THEN REWRITE_TAC[HT_CARRIER_IN];ALL_TAC] THEN
  ABBREV_TAC `q = ht_ulam (u:ht_cosmos) t
        (\f. ht_uapp u (ht_uall u s) (ht_ulam u s (\k. p (ht_uapp u f k))))` THEN
  SUBGOAL_THEN `q IN ht_uspace (u:ht_cosmos) t (ht_ubool u) /\
    (!f. f IN t ==> (ht_uapp u q f = ht_bit u T <=> f = ht_ulam u s (\k. (d:B->A) v)))`
    STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) && rhs(concl th) = `q:A`)) THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_USPACE_IN THEN ASM_SIMP_TAC[HT_BIT_IN];
      ASM_SIMP_TAC[HT_UAPP;HT_BIT_EQ]];ALL_TAC] THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`t:A->bool`;`q:A`] HT_CHOICE_CODE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_HOST_TAG = prove
 (`!(u:ht_cosmos) s t x y z.
    ht_universe_ok u /\ ht_usmall u s /\ ht_usmall u t /\ x IN t /\
    x = ht_uapp u (ht_ulam u s (\k. y)) z ==> x = y`,
  REWRITE_TAC[ht_universe_ok] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `z IN (s:A->bool)` THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `(x:A) IN t` THEN ASM_SIMP_TAC[]);;

let HT_HOST_SMALL_TAG = prove
 (`!(u:ht_cosmos) s. ht_universe_ok u ==>
     ht_usmall u (if ht_usmall u s then s else ht_ubool u)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[HT_UBOOL_SMALL]);;
