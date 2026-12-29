(* A segment is checked in its own local signature. Its X policy may
   cite earlier checked exports. Reconstruct proofs in the accumulated
   signature while eliminating these additional grants, including in
   the witnesses for fresh subset types. *)
needs "../proof/full_fermat.ml";;

let ht_cut_grants = new_definition
 `ht_cut_grants policy exports p <=> policy p \/ MEM p exports`;;

let ht_cut_context = new_definition
 `ht_cut_context policy ds exports <=>
    ht_theory policy ds /\ (!p. MEM p exports ==> ht_xproof policy ds [] p)`;;

let HT_CUT_TRANSPORT = prove
 (`!grant ds h p. ht_xproof grant ds h p ==> !policy es.
    ht_signature es /\ ht_retains es ds /\
    (!q. grant q ==> policy q \/ ht_xproof policy es [] q)
    ==> ht_xproof policy es h p`,
  GEN_TAC THEN MATCH_MP_TAC ht_xproof_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_CASES_TAC `ht_xproof policy es [] p` THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MATCH_MP_TAC (el 0 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_RETAIN_LANGUAGE];
    MATCH_MP_TAC (el 1 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`d:ht_entry`;`p:term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_RETAIN_TERMS;ht_retains];
    MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`r:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_RETAIN_TERMS;HT_RETAIN_RULE]]);;

let HT_CUT_PROOF = prove
 (`!policy es exports ds h p.
     ht_cut_context policy es exports /\ ht_retains es ds /\
     ht_xproof (ht_cut_grants policy exports) ds h p ==> ht_xproof policy es h p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_cut_context] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> MATCH_MP_TAC (MATCH_MP HT_CUT_TRANSPORT th)) THEN
  ASM_SIMP_TAC[ht_cut_grants;HT_THEORY_SIGNATURE] THEN ASM_MESON_TAC[]);;

let HT_CUT_WITNESS = prove
 (`!policy es exports ds d.
     ht_cut_context policy es exports /\ ht_retains es ds /\
     ht_inhabited (ht_cut_grants policy exports) ds d ==> ht_inhabited policy es d`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_inhabited] THEN MESON_TAC[HT_RETAIN_LANGUAGE;HT_CUT_PROOF]);;

let ht_cut_insert = new_definition
 `ht_cut_insert d es =
    if MEM d es then SOME es
    else if ht_can_declare es d then SOME(CONS d es) else NONE`;;

let ht_cut_merge = new_recursive_definition list_RECURSION
 `(ht_cut_merge base [] = SOME base) /\
  (ht_cut_merge base (CONS d ds) =
    ht_bind (ht_cut_merge base ds) (ht_cut_insert d))`;;

let HT_CUT_INSERT = prove
 (`!policy exports ds d es es'.
    ht_cut_context policy es exports /\ ht_retains es ds /\
    ht_inhabited (ht_cut_grants policy exports) ds d /\ ht_cut_insert d es = SOME es'
    ==> ht_cut_context policy es' exports /\ ht_retains es' (CONS d ds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_inhabited policy es d` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_CUT_WITNESS THEN
    MAP_EVERY EXISTS_TAC [`exports:term list`;`ds:ht_entry list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `ht_cut_insert d es = SOME es'` THEN REWRITE_TAC[ht_cut_insert] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_OPTION_GUARD;option_INJ] THENL
   [DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ht_retains;MEM];
    STRIP_TAC THEN SUBST1_TAC (SYM (ASSUME `CONS d es = es':ht_entry list`))] THEN
  SUBGOAL_THEN `ht_theory policy (CONS d es)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_theory;ht_cut_context];ALL_TAC] THEN
  REWRITE_TAC[ht_cut_context] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[HT_THEORY_STEP;ht_cut_context];ASM_MESON_TAC[ht_retains;MEM]]);;

let HT_CUT_MERGE = prove
 (`!policy exports base ds es.
    ht_cut_context policy base exports /\
    ht_theory (ht_cut_grants policy exports) ds /\
    ht_cut_merge base ds = SOME es ==>
    ht_cut_context policy es exports /\ ht_retains es ds`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [SIMP_TAC[ht_cut_merge;option_INJ;ht_retains;MEM] THEN MESON_TAC[];
    REWRITE_TAC[ht_cut_merge;HT_BIND;ht_theory] THEN
    ASM_MESON_TAC[HT_CUT_INSERT]]);;
