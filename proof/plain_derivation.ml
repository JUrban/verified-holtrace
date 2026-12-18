(* The induction only needs the closed facts actually authorized by
   this signature. In particular it has no oracle for theorem imports. *)
needs "../proof/plain_subrules.ml";;

let ht_grants = new_definition
 `ht_grants policy ds facts <=>
    (!p. policy p /\ ht_in_language ds p /\ ht_wt p /\ typeof p = Bool ==> facts (ht_to_view p)) /\
    (!d p. MEM d ds /\ MEM p (ht_entry_facts d) ==>
         ?v. ht_localize p [] = ht_view_code v /\ facts v)`;;

let HT_LIFT_AXIOM = prove
 (`!ds facts p v. ht_localize p [] = ht_view_code v /\ facts v ==> ht_direct_lift ds facts [] p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_direct_lift] THEN
  MAP_EVERY EXISTS_TAC [`{}:ht_view_tm->bool`;`v:ht_view_tm`] THEN
  ASM_REWRITE_TAC[HT_IMAGE_BASE;IMAGE_CLAUSES] THEN
  MATCH_MP_TAC (ht_plain_rule 0) THEN ASM_REWRITE_TAC[]);;

let ht_xproof_STRONG = derive_strong_induction(ht_xproof_RULES,ht_xproof_INDUCT);;

let HT_XPROOF_LIFT = prove
 (`!policy ds h p. ht_xproof policy ds h p ==>
     !facts. ht_grants policy ds facts ==> ht_direct_lift ds facts h p`,
  GEN_TAC THEN MATCH_MP_TAC ht_xproof_STRONG THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [ASM_MESON_TAC[ht_grants;HT_TO_VIEW;HT_LIFT_AXIOM];
    MATCH_MP_TAC HT_LIFT_MATCH THEN MAP_EVERY EXISTS_TAC [`[]:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_grants;HT_LIFT_AXIOM];
    MATCH_MP_TAC HT_LIFT_MATCH THEN MAP_EVERY EXISTS_TAC [`h:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_LIFT_STEP THEN
    MAP_EVERY EXISTS_TAC [`r:ht_rule`;`db:(term list#term)list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_LIFT_DB THEN
    EXISTS_TAC `policy:term->bool` THEN ASM_MESON_TAC[]]);;

let HT_XPROOF_DIRECT = prove
 (`!policy ds h p facts. ht_xproof policy ds h p /\ ht_grants policy ds facts ==>
    ht_plain_derives (ht_arity ds) (ht_plain_symbol ds) facts
      (IMAGE ht_to_view (set_of_list h)) (ht_to_view p)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    STRIP_ASSUME_TAC (REWRITE_RULE[ALL] (MATCH_MP HT_XPROOF_FORMED (CONJUNCT1 th))) THEN
    STRIP_ASSUME_TAC (REWRITE_RULE[ht_direct_lift] (MATCH_MP (MATCH_MP HT_XPROOF_LIFT (CONJUNCT1 th)) (CONJUNCT2 th)))) THEN
  SUBGOAL_THEN `ht_to_view p = t` SUBST1_TAC THENL
   [ASM_MESON_TAC[HT_VIEW_CODE_INJ;HT_TO_VIEW]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE ht_to_view (set_of_list h) = hs` SUBST1_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `ht_image h = IMAGE ht_view_code hs` THEN
  UNDISCH_TAC `ALL (ht_in_language ds) h` THEN
  REWRITE_TAC[GSYM ALL_MEM;ht_image;ht_local_list;SET_OF_LIST_MAP;
              EXTENSION;IN_IMAGE;IN_SET_OF_LIST] THEN
  MESON_TAC[HT_VIEW_CODE_INJ;HT_TO_VIEW]);;
