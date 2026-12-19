(* Relative model existence for the complete FLT history. No model
   of the checked declaration history is required from the caller. *)
needs "../proof/infinity_codes.ml";;

let HT_PFLT_PREFIX_AXIOMS = prove
 (`!(u:ht_cosmos) i es. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i /\
    ht_ppinned es ==> ht_axioms_hold u i (set_of_list ht_pflt_axioms) es`,
  REWRITE_TAC[ht_axioms_hold;ht_valuations;REWRITE_RULE[IN] IN_SET_OF_LIST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_pflt_axioms;MEM] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `rho:string->A ht_sort` ASSUME_TAC)
     (CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [MATCH_MP_TAC (SPEC_ALL HT_ETA_VALID);
    MATCH_MP_TAC (SPEC_ALL HT_CHOICE_VALID);
    MATCH_MP_TAC (SPEC_ALL HT_INFINITY_VALID)] THEN
  ASM_REWRITE_TAC[]);;

let HT_PFLT_MODEL = prove
 (`!(u:ht_cosmos) i es.
    ht_universe_ok u /\ ht_usmall u i /\ INFINITE i /\ ht_pflt_result es ==>
    ?ops c. ht_realizes u i es ops c /\
            ht_models u (ht_valuations u ops c) (set_of_list ht_pflt_axioms) es /\
            (?d v. ht_valuations u ops c d v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_INHABITED_MODEL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ht_pflt_result];
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_PFLT_PREFIX_AXIOMS THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PPREFIX THEN
    EXISTS_TAC `more:ht_plain_entry list` THEN ASM_MESON_TAC[]]);;

let HT_FLT_CHECK_MODEL = prove
 (`!bs ds. ht_flt_check bs = SOME ds ==>
    !(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
    ?ops c. ht_realizes u i (MAP ht_translate ds) ops c /\
            ht_models u (ht_valuations u ops c) (set_of_list ht_pflt_axioms) (MAP ht_translate ds) /\
            (?d v. ht_valuations u ops c d v) /\
            (!d v. ht_valuations u ops c d v ==>
                  ht_veval u d v [] (ht_plain_view ht_pflt_goal) = ht_bit u T)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`i:A->bool`;`MAP ht_translate ds`] HT_PFLT_MODEL) THEN
  ASM_SIMP_TAC[HT_FLT_CHECK_PLAIN] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_THEN (fun th ->
    REWRITE_TAC[th] THEN STRIP_ASSUME_TAC th) THEN
  ASM_MESON_TAC[HT_FLT_CHECK_VALID]);;
