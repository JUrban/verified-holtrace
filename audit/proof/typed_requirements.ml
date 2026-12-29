(* In direct syntax a type application is identified by its operator
   number. Subset claim vectors also expose the predicate, parameters
   and both conversion functions. They do not carry the display name. *)
needs "../../proof/typed_task.ml";;
needs "../../proof/intro_cover.ml";;
needs "../../proof/typed_pins.ml";;

let ht_entry_shape = new_recursive_definition ht_plain_entry_RECURSION
 `(ht_entry_shape (HPDefine n b t) = HPDefine n b t) /\
  (ht_entry_shape (HPSubset n k a r vs b p) = HPSubset "" k a r vs b p)`;;

let HT_ANCHOR_SHAPE = prove
 (`!d e. ht_anchor_words d = ht_anchor_words e ==>
    ht_entry_shape (ht_translate d) = ht_entry_shape (ht_translate e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  STRUCT_CASES_TAC (SPEC `e:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_anchor_words;HT_EXPECT_INJ;ht_anchor_fact;ht_user;ht_defeq;
    ht_bijections;LET_DEF;LET_END_DEF;SND;equation;term_DISTINCT;term_INJ;
    ht_const;CONS_11;type_INJ;HT_TYAPP_INJ;HT_ANCHOR_VARS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_translate;ht_entry_shape]);;

let ht_task_vectors = new_definition
 `ht_task_vectors job = MAP ht_anchor_words (REVERSE (ht_task_plan job))`;;

let ht_task_anchors = new_definition
 `ht_task_anchors job ds ws <=>
    !e. MEM e (ht_task_plan job) ==>
        (?d. MEM d ds /\ ht_anchor_words d = ht_anchor_words e /\
             (ht_anchor_named e ==> d = e)) \/ MEM (ht_anchor_words e) ws`;;

let HT_TASK_START = prove
 (`ht_task_anchors job [] (ht_task_vectors job)`,
  REWRITE_TAC[ht_task_anchors;ht_task_vectors;MEM;MEM_MAP;HT_ANCHOR_REVERSE] THEN
  MESON_TAC[]);;

let HT_TASK_MORE = prove
 (`!ds ws d. ht_task_anchors job ds ws ==> ht_task_anchors job (CONS d ds) ws`,
  REWRITE_TAC[ht_task_anchors;MEM] THEN MESON_TAC[]);;

let HT_TASK_STEP = prove
 (`!ds w ws tm.
    ht_indexed ds /\ ht_task_anchors job ds (CONS w ws) /\
    (?d. MEM d ds /\ tm = ht_anchor_fact d) /\ w = ht_expected_term tm ==>
    ht_task_anchors job ds ws`,
  REWRITE_TAC[ht_task_anchors;MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `e:ht_entry` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `e:ht_entry`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ht_expected_term tm = ht_anchor_words d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_anchor_words];ALL_TAC] THEN
  ASM_MESON_TAC[HT_ANCHOR_IDENTIFIES]);;

let ht_task_check = new_definition
 `ht_task_check job bs =
    ht_bind (ht_full_check (ht_task_policy job) bs)
      (\r. if SND r = ([],ht_task_goal job) /\ ht_task_anchors job (FST r) []
           then SOME(FST r) else NONE)`;;

let HT_TASK_DONE = prove
 (`!bs ds. ht_full_check (ht_task_policy job) bs = SOME(ds,[],ht_task_goal job) /\
            ht_task_anchors job ds [] ==> ht_task_check job bs = SOME ds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_task_check;ht_bind;FST;SND]);;

let HT_TASK_ACCEPT = prove
 (`!job bs ds. ht_task_check job bs = SOME ds ==>
    ht_full_check (ht_task_policy job) bs = SOME(ds,[],ht_task_goal job) /\
    ht_task_anchors job ds []`,
  REWRITE_TAC[ht_task_check;HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;option_INJ;PAIR_EQ] THEN
  MESON_TAC[]);;

let ht_task_result = new_definition
 `ht_task_result job es <=>
    ht_ptheory (IMAGE ht_decode_tm (ht_task_policy job)) es /\
    (!e. MEM e (ht_task_plan job) ==> ?d. MEM d es /\
      ht_entry_shape d = ht_entry_shape (ht_translate e) /\
      (ht_anchor_named e ==> d = ht_translate e)) /\
    ht_pgood es (ht_decode_tm (ht_task_goal job)) HBoolT /\
    ht_pclosed (ht_decode_tm (ht_task_goal job)) /\
    ht_pderives (IMAGE ht_decode_tm (ht_task_policy job)) es {}
      (ht_plain_view (ht_decode_tm (ht_task_goal job)))`;;

let HT_TASK_PLAIN = prove
 (`!bs ds. ht_task_check job bs = SOME ds ==> ht_task_result job (MAP ht_translate ds)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_TASK_ACCEPT) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o MATCH_MP HT_FULL_SOUND) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_THEORY_SIGNATURE) THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`ht_task_goal job`] HT_TRANSLATE_BODY) THEN
  ASM_REWRITE_TAC[HT_TASK_FIELDS;HT_PLAIN_BOOL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ht_task_result;HT_TRANSLATE_THEORY] THEN CONJ_TAC THENL
   [FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_task_anchors;MEM] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_task_anchors`)) THEN
    REWRITE_TAC[MEM_MAP] THEN MESON_TAC[HT_ANCHOR_SHAPE];
    FIRST_ASSUM (MP_TAC o MATCH_MP HT_XPROOF_PLAIN) THEN
    REWRITE_TAC[ht_to_view;set_of_list;IMAGE_CLAUSES]]);;

let HT_TASK_FERMAT = prove
 (`!bs ds. ht_task_check ht_fermat_task bs = SOME ds ==> ht_flt_check bs = SOME ds`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_TASK_ACCEPT) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_task_anchors;HT_FERMAT_TASK;HT_FERMAT_POLICY;MEM]) THEN
  ASM_REWRITE_TAC[ht_flt_check;ht_bind;FST;SND;HT_OPTION_GUARD;GSYM ALL_MEM] THEN
  MP_TAC(REWRITE_RULE[GSYM ALL_MEM] HT_ANCHOR_NAMED) THEN ASM_MESON_TAC[]);;
