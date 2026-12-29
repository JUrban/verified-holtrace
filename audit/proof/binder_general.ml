(* Compare the proof history in the spelling of the specification.
   The final exact comparison, including the check on generated type
   parameters, still applies to every shared declaration. *)
needs "../../proof/binder_entry.ml";;

let HT_SIGNATURE_BINDERS = prove
 (`!ds. ht_signature ds ==> !d. MEM d ds ==> ht_user_binders (ht_body d)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_signature;MEM] THEN
  STRIP_TAC THEN GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [UNDISCH_TAC `ht_can_declare t h` THEN SPEC_TAC (`h:ht_entry`,`h:ht_entry`) THEN
    MATCH_MP_TAC ht_entry_INDUCT THEN REWRITE_TAC[ht_body;ht_can_declare] THEN
    MESON_TAC[HT_LANGUAGE_BINDERS];ASM_MESON_TAC[]]);;

let HT_RETYPE_BINDERS = prove
 (`!g d. ht_user_binders (ht_body (ht_retype_entry g d)) <=> ht_user_binders (ht_body d)`,
  GEN_TAC THEN SUBGOAL_THEN `!t. ht_user_binders (ht_retype_tm g t) <=> ht_user_binders t`
    ASSUME_TAC THENL
   [MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_retype_tm;ht_user_binders] THEN
    MESON_TAC[];MATCH_MP_TAC ht_entry_INDUCT THEN ASM_REWRITE_TAC[ht_retype_entry;ht_body]]);;

let ht_familiar = new_recursive_definition list_RECURSION
 (`(ht_familiar [] d = d) /\
   (ht_familiar (CONS h t) d =
      if ht_overlap h d then
        let e = ht_retype_entry (ht_swaps (ht_counter_swaps h d)) h in
        if ht_binder_match d e then e else d
      else ht_familiar t d)`);;

let HT_FAMILIAR = prove
 (`!src ds. ht_signature src /\ ht_signature ds ==> ht_rebinding ds (ht_familiar src)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_rebinding;ht_familiar;LET_DEF;LET_END_DEF] THENL
   [MESON_TAC[HT_SIGNATURE_BINDERS;HT_BINDER_MATCH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `ds:ht_entry list`) THEN
  UNDISCH_TAC `ht_signature (CONS h t)` THEN
  SIMP_TAC[ht_rebinding;ht_signature] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_RETYPE_BINDERS;CONJUNCT1 HT_BINDER_MATCH]) THEN
  ASM_MESON_TAC[HT_SIGNATURE_BINDERS;ht_signature;MEM]);;

let HT_FAMILIAR_CONTEXT = prove
 (`!gs src qs ds ps. ht_read_spec gs = SOME(src,qs) /\ ht_cut_context ht_flt_policy ds ps ==>
     ht_cut_context ht_flt_policy (MAP (ht_familiar src) ds) ps /\
     ht_rebinding ds (ht_familiar src)`,
  REWRITE_TAC[ht_cut_context] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_rebinding ds (ht_familiar src)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_FAMILIAR;HT_READ_GOALS_SIGNATURE;HT_THEORY_SIGNATURE];
    ASM_MESON_TAC[HT_REBIND_PROOF;HT_REBIND_THEORY]]);;

let ht_binder_requests = new_definition
 `ht_binder_requests gs files =
    ht_bind (ht_read_spec gs) (\g.
    ht_bind (ht_file_series (FST g) files [] []) (\r.
      if ht_confirm (FST g) (SND g) (MAP (ht_familiar (FST g)) (FST r)) (SND r)
      then SOME(LENGTH(SND g)) else NONE))`;;

let HT_BINDER_COUNT = prove
 (`!gs files n. ht_binder_requests gs files = SOME n ==>
    ht_request_positions gs HAS_SIZE n`,
  REWRITE_TAC[ht_binder_requests;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ;
              FST;SND;ht_read_spec] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_request_positions;option_INJ;UNWIND_THM1;
                  SET_RULE `({i | i IN s}:num->bool) = s`] THEN
  ASM_MESON_TAC[HT_X_POSITIONS_SIZE]);;

let HT_BINDER_HISTORY = prove
 (`!gs files n. ht_binder_requests gs files = SOME n ==>
    ?src ds. ht_same_language gs n src ds /\
             ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
             (!h p. ht_series_claim src files [] [] (h,p) ==>
                 ht_pderives (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds)
                   (IMAGE ht_to_view (set_of_list h)) (ht_to_view p)) /\
             (!p. ht_nonstandard gs p ==>
                  (?q. ht_series_claim src files [] [] ([],q) /\ ht_discharge p q) /\
                  ht_in_language (ht_shared src ds) p /\
                  ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                              (MAP ht_translate ds) {} (ht_to_view p))`,
  REWRITE_TAC[ht_binder_requests;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ;FST;SND] THEN
  SUBGOAL_THEN `ht_cut_context ht_flt_policy [] []` (LABEL_TAC "init") THENL
   [REWRITE_TAC[ht_cut_context;ht_theory;MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `src:ht_entry list`
    (X_CHOOSE_THEN `qs:term list` (CONJUNCTS_THEN2 (LABEL_TAC "goals")
     (X_CHOOSE_THEN `ds:ht_entry list` (X_CHOOSE_THEN `ps:term list`
       (CONJUNCTS_THEN2 (LABEL_TAC "files") (CONJUNCTS_THEN2 (LABEL_TAC "confirm") ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`MAP (ht_familiar src) ds`] THEN
  SUBST1_TAC (SYM (ASSUME `LENGTH (qs:term list) = n`)) THEN
  USE_THEN "init" (fun init -> USE_THEN "files" (fun run ->
    STRIP_ASSUME_TAC (MATCH_MP HT_SERIES_CLAIMS (CONJ init run)) THEN
    USE_THEN "goals" (fun spec -> USE_THEN "confirm" (fun cf ->
      let ctx,rebind = CONJ_PAIR(MATCH_MP HT_FAMILIAR_CONTEXT
        (CONJ spec (MATCH_MP HT_FILE_SERIES (CONJ init run)))) in
      ASSUME_TAC rebind THEN STRIP_ASSUME_TAC (MATCH_MP HT_CONFIRM
        (CONJ spec (CONJ ctx cf))))))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_XPROOF_PLAIN;HT_REBIND_PROOF];
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "confirm" (MP_TAC o REWRITE_RULE[ht_confirm;ht_answers;GSYM ALL_MEM;GSYM EX_MEM]) THEN
      ASM_MESON_TAC[HT_NONSTANDARD;MEM];ASM_MESON_TAC[]]]);;

let HT_BINDER_REQUESTS = prove
 (`!gs files n. ht_binder_requests gs files = SOME n ==>
    ?src ds. ht_same_language gs n src ds /\
             ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
             (!p. ht_nonstandard gs p ==>
                  ht_in_language (ht_shared src ds) p /\
                  ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                              (MAP ht_translate ds) {} (ht_to_view p))`,
  MESON_TAC[HT_BINDER_HISTORY]);;
