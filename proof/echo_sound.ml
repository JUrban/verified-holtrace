(* The postcondition refers only to the two original files. In particular
   every request has a witness in the proof, before the appendix. *)
needs "../../proof/echo_identify.ml";;
needs "../../proof/request_answer.ml";;

let ht_echo_result = new_definition
 `ht_echo_result gs bs n <=>
    ht_request_positions gs HAS_SIZE n /\
    ?src ds lines.
      ht_same_language gs n src ds /\ ht_echo_well_formed bs ds lines /\
      ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
      (!p. ht_nonstandard gs p ==>
           (?q t. ht_has_claim ht_flt_policy lines ht_full_initial ([],q) /\
                  ACONV q t /\ ht_discharge p t) /\
           ht_in_language (ht_shared src ds) p /\
           ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                       (MAP ht_translate ds) {} (ht_to_view p)) /\
      (!h p. ht_has_claim ht_flt_policy lines ht_full_initial (h,p) ==>
         ht_pderives (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds)
           (IMAGE ht_to_view (set_of_list h)) (ht_to_view p))`;;

let HT_ECHO_RESULT = prove
 (`!gs bs n. ht_echo_result gs bs n ==> ht_requests_proved gs n`,
  REWRITE_TAC[ht_echo_result;ht_requests_proved] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`ds:ht_entry list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_ECHO_DISCHARGE = prove
 (`!policy ds p q t. ht_in_language ds p /\ ht_xproof policy ds [] q /\
     ACONV q t /\ ht_discharge p t
    ==> ht_pderives (IMAGE ht_decode_tm policy) (MAP ht_translate ds) {} (ht_to_view p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_discharge;GSYM HT_LOCAL_ACONV] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_in_language ds q` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_XPROOF_FORMED;ALL];ALL_TAC] THEN
  SUBGOAL_THEN `ht_view_inst (ht_goal_sub t p) (ht_to_view q) = ht_to_view p`
   (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM HT_VIEW_CODE_INJ;HT_VIEW_CODE_INST] THEN
    ASM_SIMP_TAC[GSYM (SPEC `ds:ht_entry list` HT_TO_VIEW)];
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[ht_pderives;set_of_list;IMAGE_CLAUSES] o
      MATCH_MP HT_XPROOF_PLAIN) THEN
    REWRITE_TAC[ht_pderives] THEN DISCH_THEN (fun th ->
      ACCEPT_TAC (REWRITE_RULE[IMAGE_CLAUSES]
       (MATCH_MP (ht_plain_rule 10) (CONJ th
         (SPECL [`t:term`;`p:term`;`ht_parity (MAP ht_translate ds)`] HT_GOAL_SUB))))) ]);;

let HT_ECHO_LANGUAGE = prove
 (`!gs src qs ds plan ys. ht_read_spec gs = SOME(src,qs) /\
     ht_probe_guard ys src ht_echo_goal plan /\ ht_signature ds /\
     ht_retains ds plan /\ ht_retains ds src
     ==> ht_same_language gs (LENGTH qs) src ds`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_probe_guard] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_READ_GOALS_SIGNATURE) THEN
  ASM_SIMP_TAC[ht_same_language;option_INJ;PAIR_EQ;HT_SCALE_AGREE] THEN
  CONJ_TAC THENL [EXISTS_TAC `qs:term list` THEN REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_standard_meanings;GSYM ALL_MEM]) THEN
    REWRITE_TAC[ht_standard_meanings;GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC HT_SCALE_BASIS THEN EXISTS_TAC `plan:ht_entry list` THEN ASM_REWRITE_TAC[]]);;

let ht_echo_guard = new_definition
 `ht_echo_guard gs bs extra qs src plan <=>
    ht_read_spec gs = SOME(src,qs) /\
    ~(ht_echo_edge bs extra = []) /\ HD(ht_echo_edge bs extra) = 10 /\
    ?ys ps. ht_lines (TL(ht_echo_edge bs extra)) = SOME ys /\
            ht_probe_guard ys src ht_echo_goal plan /\
            ht_echo_rows ys src [] [] F = SOME ps /\
            ALL (\p. ht_in_language src p /\ EX (ht_discharge p) ps) qs`;;

let HT_ECHO_GATE = prove
 (`!gs bs extra files n.
    ht_echo_gate gs (CONS (ht_echo_edge bs extra) files) = SOME n ==>
    ?src qs plan. n = LENGTH qs /\ ht_echo_guard gs bs extra qs src plan /\
                  MAP (\bs. ht_scale_unpack bs 256) files = ht_scale_vectors ht_echo_goal plan`,
  REWRITE_TAC[ht_echo_gate;HT_BIND;EXISTS_PAIR_THM;NOT_CONS_NIL;HD;TL] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `src:ht_entry list`
    (X_CHOOSE_THEN `qs:term list` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;HT_BIND;FST;SND;ht_echo_test;
       LET_DEF;LET_END_DEF;HT_OPTION_GUARD;option_INJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `ys:(num list)list` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `ps:term list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`qs:term list`] THEN
  FIRST_ASSUM (fun th -> if mem (fst(strip_comb(concl th))) [`ht_scale_guard`;`ht_probe_guard`]
    then EXISTS_TAC (rand(concl th)) else failwith "guard") THEN
  ASM_REWRITE_TAC[ht_echo_guard] THEN ASM_MESON_TAC[HT_PROBE_LEGACY]);;

let HT_ECHO_SOUND = prove
 (`!gs bs extra src qs plan ds.
    ht_echo_guard gs bs extra qs src plan /\
    ht_task_check (ht_task_make(ht_echo_goal,ht_flt_axioms,plan)) (APPEND bs extra) = SOME ds
    ==> ht_echo_result gs bs (LENGTH qs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_echo_guard] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
      STRIP_ASSUME_TAC(MATCH_MP HT_PROBE_CHECK (CONJ h i)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FULL_SOUND) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_THEORY_SIGNATURE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o BETA_RULE o GEN_REWRITE_RULE I [HT_BIND] o
    GEN_REWRITE_RULE LAND_CONV [ht_full_check]) THEN
  SUBGOAL_THEN `?lines. ht_read_lines bs = SOME lines /\ x = APPEND lines ys`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_ECHO_FRAME THEN EXISTS_TAC `extra:num list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `x = APPEND (lines:(num list)list) ys`) THEN
  SUBGOAL_THEN `ht_retains ds plan /\ ht_retains ds src` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_PROBE_INCLUSION THEN
    MAP_EVERY EXISTS_TAC [`ys:(num list)list`;`ht_echo_goal`;`lines:(num list)list`;
      `ht_flt_policy`;`ht_full_initial`;`[]:term list,ht_echo_goal`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ECHO_TAGS];ALL_TAC] THEN
  MP_TAC(SPECL [`lines:(num list)list`;`src:ht_entry list`;`ds:ht_entry list`;
                `ys:(num list)list`;`ps:term list`;`[]:term list,ht_echo_goal`;`bs:num list`] HT_ECHO_HITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ht_echo_result] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[HT_SCALE_OCCURRENCES];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`ds:ht_entry list`;`lines:(num list)list`] THEN
  ASM_SIMP_TAC[HT_TRANSLATE_THEORY;HT_SCALE_SHARED] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_ECHO_LANGUAGE THEN MAP_EVERY EXISTS_TAC [`plan:ht_entry list`;`ys:(num list)list`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:term` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ht_in_language src p /\ EX (ht_discharge p) ps` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM;HT_NONSTANDARD];ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GSYM EX_MEM]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC HT_ECHO_DISCHARGE THEN ASM_MESON_TAC[HT_RETAIN_LANGUAGE];
    ASM_MESON_TAC[HT_XPROOF_PLAIN]]);;
