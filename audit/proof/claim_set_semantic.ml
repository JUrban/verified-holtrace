(* The representative-change rule preserves Model validity. *)
(* Load Model first, using either the original or the two namespace
   changes needed for the x86 theory. *)
needs "../proof/claim_set.ml";;

let HT_MATCH_TRUE = prove
 (`!sigma tau h k. type_valuation tau /\ term_valuation tau sigma /\
     ALL (\t. t has_type Bool) h /\ ALL (\t. t has_type Bool) k /\
     ALL (\t. EX (ACONV t) k) h /\
     ALL (\t. semantics sigma tau t = True) k
     ==> ALL (\t. semantics sigma tau t = True) h`,
  REWRITE_TAC[GSYM ALL_MEM;GSYM EX_MEM] THEN
  MESON_TAC[SEMANTICS_ACONV;welltyped]);;

let HT_MATCHES_SEMANTIC = prove
 (`!h p k q. (h |= p) /\ ht_matches (h,p) (k,q) ==> k |= q`,
  REWRITE_TAC[ht_matches;sequent;ALL;HT_HAS_TYPE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `semantics sigma tau p = True` ASSUME_TAC THENL
   [FIRST_X_ASSUM (fun th -> MATCH_MP_TAC(SPECL [`sigma:string#type->V`;`tau:string->V`] th)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_MATCH_TRUE THEN EXISTS_TAC `k:term list` THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SEMANTICS_ACONV;welltyped]]);;

let HT_STEP_SEMANTIC = prove
 (`!r db h p. (!i a b. ht_get db i a b ==> a |= b) /\ ht_step r db h p
               ==> h |= p`,
  MATCH_MP_TAC ht_rule_INDUCT THEN REWRITE_TAC[ht_step;WELLTYPED_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
    map (fun th -> MESON_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] th])
      [REFL_correct;ASSUME_correct;BETA_correct;TRANS_correct;MK_COMB_correct;
       ABS_correct;EQ_MP_correct;DEDUCT_ANTISYM_RULE_correct;INST_correct;INST_TYPE_correct]);;

let HT_DERIVES_SEMANTIC = prove
 (`!h p. ht_derives h p ==> h |= p`,
  MATCH_MP_TAC ht_derives_INDUCT THEN REWRITE_TAC[HT_STEP_SEMANTIC;HT_MATCHES_SEMANTIC]);;

let HT_SET_SEMANTIC = prove
 (`!bs h p. ht_set_check bs = SOME(h,p) ==> ht_derives h p /\ (h |= p)`,
  MESON_TAC[HT_SET_SOUND;HT_DERIVES_SEMANTIC]);;
