(* Only the initial state is empty. Each file keeps its own slot numbers,
   namespace of export labels and declaration order. X can cite only the
   fixed policy or a conclusion published by a strictly earlier file. *)
needs "../proof/cut_stream.ml";;
needs "../proof/host_fermat.ml";;

let ht_cut_extend = new_definition
 `ht_cut_extend ids policy base exports bs =
    ht_bind (ht_cut_file ids (ht_cut_grants policy exports) bs) (\r.
    ht_bind (ht_cut_merge base (FST r)) (\es.
      SOME(es,APPEND (SND r) exports)))`;;

let HT_CUT_COLLECT = prove
 (`!policy es exports ds ps.
    ht_cut_context policy es exports /\ ht_retains es ds /\
    ht_cut_proved (ht_cut_grants policy exports) ds ps ==>
    ht_cut_context policy es (APPEND ps exports)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_cut_context;MEM_APPEND] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ht_cut_context];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN DISJ_CASES_TAC THENL
   [MATCH_MP_TAC HT_CUT_PROOF THEN
    MAP_EVERY EXISTS_TAC [`exports:term list`;`ds:ht_entry list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_cut_proved];
    ASM_MESON_TAC[ht_cut_context]]);;

let HT_CUT_EXTEND = prove
 (`!ids policy base exports bs es more.
    ht_cut_context policy base exports /\
    ht_cut_extend ids policy base exports bs = SOME(es,more) ==>
    ht_cut_context policy es more`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_cut_extend;HT_BIND;EXISTS_PAIR_THM;
    FST;SND;option_INJ;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "base") (X_CHOOSE_THEN `ds:ht_entry list`
    (X_CHOOSE_THEN `ps:term list` (CONJUNCTS_THEN2
      (fun th -> STRIP_ASSUME_TAC (MATCH_MP HT_CUT_FILE th))
      (X_CHOOSE_THEN `result:ht_entry list` STRIP_ASSUME_TAC))))) THEN
  SUBST_ALL_TAC (ASSUME `result = es:ht_entry list`) THEN
  SUBST1_TAC (SYM (ASSUME `APPEND ps exports = more:term list`)) THEN
  MATCH_MP_TAC HT_CUT_COLLECT THEN EXISTS_TAC `ds:ht_entry list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_CUT_MERGE]);;

let ht_cut_walk = new_recursive_definition list_RECURSION
 `(ht_cut_walk ids policy [] base exports = SOME(base,exports)) /\
  (ht_cut_walk ids policy (CONS bs files) base exports =
    ht_bind (ht_cut_extend ids policy base exports bs)
      (\r. ht_cut_walk ids policy files (FST r) (SND r)))`;;

let HT_CUT_WALK = prove
 (`!ids policy files base exports es more.
    ht_cut_context policy base exports /\
    ht_cut_walk ids policy files base exports = SOME(es,more) ==>
    ht_cut_context policy es more`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_cut_walk;option_INJ;PAIR_EQ] THEN MESON_TAC[];
    REWRITE_TAC[ht_cut_walk;HT_BIND;EXISTS_PAIR_THM;FST;SND] THEN
    ASM_MESON_TAC[HT_CUT_EXTEND]]);;

let ht_cut_check = new_definition
 `ht_cut_check ids policy plan goal files =
    ht_bind (ht_cut_walk ids policy files [] []) (\r.
      if MEM goal (SND r) /\ ALL (\d. MEM d (FST r)) plan
      then SOME(FST r) else NONE)`;;

let HT_CUT_CHECK_SOUND = prove
 (`!ids policy plan goal files ds. ht_cut_check ids policy plan goal files = SOME ds ==>
    ht_theory policy ds /\ ht_retains ds plan /\ ht_xproof policy ds [] goal`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_cut_check;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;
    FST;SND;option_INJ;GSYM ALL_MEM;ht_retains] THEN
  SUBGOAL_THEN `ht_cut_context policy [] []` ASSUME_TAC THENL
   [REWRITE_TAC[ht_cut_context;ht_theory;MEM];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `es:ht_entry list`
    (X_CHOOSE_THEN `ps:term list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ht_cut_context policy es ps` MP_TAC THENL
   [MATCH_MP_TAC HT_CUT_WALK THEN
    MAP_EVERY EXISTS_TAC [`ids:string->num`;`files:((num list)list)`;
      `[]:ht_entry list`;`[]:term list`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[ht_cut_context]]);;

let ht_cut_fermat = new_definition
 `ht_cut_fermat ids files = ht_cut_check ids ht_flt_policy ht_flt_plan ht_flt_goal files`;;

let HT_CUT_FERMAT = prove
 (`!ids files ds. ht_cut_fermat ids files = SOME ds ==>
    ht_pflt_result (MAP ht_translate ds)`,
  REWRITE_TAC[ht_cut_fermat] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (MP_TAC o MATCH_MP HT_CUT_CHECK_SOUND) THEN
  REWRITE_TAC[CONJ_ASSOC;GSYM ht_flt_context] THEN MATCH_ACCEPT_TAC HT_PFLT_DERIVED);;

let HT_CUT_ARITH = prove
 (`!ids files ds. ht_cut_fermat ids files = SOME ds ==>
    !(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
    (!n x y z:num.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n))`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    ACCEPT_TAC (MATCH_MP HT_PFLT_ARITH (MATCH_MP HT_CUT_FERMAT th))));;
