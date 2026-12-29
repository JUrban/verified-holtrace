(* An exact anchor in proof order may use a different binder spelling.
   Invert the spelling choice on shared entries and transport the proof
   into a history retaining the specification literally. *)
needs "../../proof/echo_discharge.ml";;
needs "../../proof/operator_transfer.ml";;
needs "../../proof/goals_basis.ml";;

let HT_MOVE_BINDERS = prove
 (`!vs d. ht_user_binders (ht_body (ht_move_entry vs d)) <=> ht_user_binders (ht_body d)`,
  GEN_TAC THEN SUBGOAL_THEN `!t. ht_user_binders (ht_move_term vs t) <=> ht_user_binders t`
    ASSUME_TAC THENL
   [MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_move_term;ht_user_binders] THEN
    MESON_TAC[];MATCH_MP_TAC ht_entry_INDUCT THEN ASM_REWRITE_TAC[ht_move_entry;ht_body]]);;

let HT_BINDER_KEY = prove
 (`!d e. ht_binder_match d e ==> ht_axiom_key e = ht_axiom_key d /\ ht_overlap d e`,
  MATCH_MP_TAC ht_entry_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_binder_match] THEN DISCH_THEN (fun th ->
    SUBST1_TAC (SYM (CONJUNCT1 th)) THEN MP_TAC (CONJUNCT2 th)) THEN
  REWRITE_TAC[ht_body;ht_set_body;ht_axiom_key;ht_overlap;ht_schemes;MAP;FST;EX;MEM] THEN
  MESON_TAC[]);;

let HT_BINDER_STANDARD = prove
 (`!ds f. ht_rebinding ds f /\ ht_standard_meanings ds ==> ht_standard_meanings (MAP f ds)`,
  REWRITE_TAC[ht_standard_meanings;ht_rebinding;GSYM ALL_MEM;MEM_MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:ht_entry` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ht_binder_match d (f d)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (fun th -> if is_forall(concl th) && is_cond(rand(snd(dest_forall(concl th))))
    then MP_TAC (SPEC `d:ht_entry` th) else failwith "standard") THEN
  SUBGOAL_THEN `!e. EX (\s. MEM (FST s) ht_axiom_names) (ht_schemes e) <=>
                       EX (\s. MEM s ht_axiom_names) (MAP FST (ht_schemes e))`
    (fun th -> ASM_SIMP_TAC[th;HT_BINDER_DOMAINS;HT_BINDER_KEY]) THEN
  REWRITE_TAC[GSYM EX_MEM;MEM_MAP] THEN MESON_TAC[]);;

let HT_BINDER_INVERSE = prove
 (`!src ds g vs. ht_signature src /\ ht_signature ds /\
      (!d. ht_binder_match d (g d)) /\
      ht_retains ds (MAP g (MAP (ht_move_entry vs) src)) ==>
    ?f. ht_rebinding ds f /\ ht_retains (MAP f ds) (MAP (ht_move_entry vs) src)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d e. MEM d src /\ MEM e src /\
       (g:ht_entry->ht_entry) (ht_move_entry vs d) = (g:ht_entry->ht_entry) (ht_move_entry vs e) ==> d = e` (LABEL_TAC "unique") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SCALE_OVERLAP THEN
    EXISTS_TAC `src:ht_entry list` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC I [GSYM (SPECL [`vs:(num#num)list`;`vs:(num#num)list`] HT_MOVE_OVERLAP)] THEN
    MATCH_MP_TAC (DISCH_ALL (CONJUNCT2 (UNDISCH (SPEC_ALL HT_BINDER_KEY)))) THEN
    ASM_MESON_TAC[CONJUNCT1(CONJUNCT2 HT_BINDER_MATCH);CONJUNCT2(CONJUNCT2 HT_BINDER_MATCH)];ALL_TAC] THEN
  SUBGOAL_THEN `?f. !d:ht_entry. (ht_binder_match d (f d) /\
              (MEM d ds ==> ht_user_binders (ht_body (f d)))) /\
              (!e. MEM e src /\ (g:ht_entry->ht_entry) (ht_move_entry vs e) = d ==> f d = ht_move_entry vs e)`
    (X_CHOOSE_THEN `f:ht_entry->ht_entry` ASSUME_TAC) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
    ASM_CASES_TAC `?e. MEM e src /\ (g:ht_entry->ht_entry) (ht_move_entry vs e) = d` THENL
     [FIRST_X_ASSUM (X_CHOOSE_THEN `e:ht_entry` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ht_move_entry vs e` THEN REWRITE_TAC[HT_MOVE_BINDERS] THEN
      REPEAT STRIP_TAC THENL
       [ASM_MESON_TAC[CONJUNCT1(CONJUNCT2 HT_BINDER_MATCH);CONJUNCT2(CONJUNCT2 HT_BINDER_MATCH)]; ASM_MESON_TAC[HT_SIGNATURE_BINDERS];
        ASM_MESON_TAC[]];
      EXISTS_TAC `d:ht_entry` THEN REWRITE_TAC[CONJUNCT1 HT_BINDER_MATCH] THEN
      ASM_MESON_TAC[HT_SIGNATURE_BINDERS]];
    EXISTS_TAC `f:ht_entry->ht_entry` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_retains;MEM_MAP]) THEN
    REWRITE_TAC[ht_rebinding;ht_retains;MEM_MAP] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `z:ht_entry` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(g:ht_entry->ht_entry) (ht_move_entry vs z)` THEN ASM_MESON_TAC[]]]);;

let HT_SPELL_ROWS = prove
 (`!g src. (!d. ht_binder_match d (g d)) ==>
    !ls tys tms wait. ht_echo_rows ls (MAP g src) tys tms wait =
                      ht_echo_rows ls src tys tms wait`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!es. ht_operators (MAP g es) = ht_operators es` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;ht_operators] THEN
    FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP HT_BINDER_DOMAINS (SPEC `h:ht_entry` th)]);
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_echo_rows;ht_full_type]]);;

let HT_BINDER_TRANSPORT = prove
 (`!gs src qs ds vs g. ht_read_spec gs = SOME(src,qs) /\
      ht_swaps vs 0 = 0 /\ ht_standard_meanings src /\ ht_standard_meanings ds /\
      ht_theory ht_flt_policy ds /\ (!d. ht_binder_match d (g d)) /\
      ht_retains ds (MAP g (MAP (ht_move_entry vs) src)) ==>
    ?f. ht_rebinding ds f /\ ht_signature (MAP f ds) /\
        ht_theory ht_flt_policy (MAP f ds) /\ ht_in_language (MAP f ds) = ht_in_language ds /\
        ht_same_language gs (LENGTH qs) src (MAP (ht_move_entry (REVERSE vs)) (MAP f ds)) /\
        ht_shared src (MAP (ht_move_entry (REVERSE vs)) (MAP f ds)) = src`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_THEORY_SIGNATURE) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_READ_GOALS_SIGNATURE) THEN
  MP_TAC (SPECL [`src:ht_entry list`;`ds:ht_entry list`;`g:ht_entry->ht_entry`;
                 `vs:(num#num)list`] HT_BINDER_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:ht_entry->ht_entry` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:ht_entry->ht_entry` THEN
  MP_TAC (SPECL [`f:ht_entry->ht_entry`;`ds:ht_entry list`] HT_BINDER_SIGNATURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HT_REBIND_THEORY;HT_BINDER_CONTEXT] THEN
  MATCH_MP_TAC HT_MOVE_LANGUAGE THEN ASM_SIMP_TAC[HT_BINDER_STANDARD]);;
