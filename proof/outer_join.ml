(* Combine the checked frame, EOF route and ordinary dispatcher.
   The remaining premise concerns only four special record paths. *)
needs "../../proof/outer_sides.ml";;

let ht_outer_active = new_definition
 `ht_outer_active a bs state_ok u input st s <=>
    ht_outer_suffix a bs u input /\ state_ok u input st s`;;

let ht_outer_join_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole goal.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc whole goal /\
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_outer_changes (FST layout)) /\
    ht_outer_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole goal ==>
    ht_outer_contract pc (word_sub stack (word 24)) (FST layout)
      (ht_outer_active a bs (ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole)) (ht_drive_saved stack ra b x y) (whole,[],goal)`;;

let HT_OUTER_JOIN = prove
 (ht_outer_join_spec,
  let fields = striplist dest_pair (mk_pair(`env:(string#term)list`,mk_pair(`fresh:bool`,ht_outer_st))) in
  let row = [`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;`more:byte list`] in
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC h THEN
    MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP (SPECL ht_outer_args HT_OUTER_FRAME) (CONJUNCT1 h)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "saved") (LABEL_TAC "frame")) THEN
  REWRITE_TAC[ht_outer_contract;ht_outer_active] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "saved" (fun f -> FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP f));
    REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "frame" (fun f ->
      FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP f)) THEN ASM_SIMP_TAC[];
    ALL_TAC;ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM;hoare] THEN
  MAP_EVERY X_GEN_TAC fields THENL
   [X_GEN_TAC `u:int64` THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    MP_TAC(SPECL (ht_outer_args @ fields @ [`u:int64`]) HT_OUTER_FINAL) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ht_opaque_live]) THEN REWRITE_TAC[ht_policy_live;ht_term_live;hoare] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`input:byte list`;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`] THEN
    STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    MP_TAC(SPECL (ht_outer_args @ row @ fields @ [`s:x86state`]) HT_OUTER_HANDLE) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`s:x86state`,`s:x86state`) THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN GEN_TAC THEN REWRITE_TAC[ht_outer_after] THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (fun l -> ASSUME_TAC(MATCH_MP HT_OUTER_SUFFIX (CONJ h l)))) THEN
    ASM_REWRITE_TAC[]]);;

let ht_outer_checked_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole goal.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc whole goal /\
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_outer_changes (FST layout)) /\
    ht_outer_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole goal ==>
    hoare x86
     (ht_outer_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits whole env /\
        ht_opaque_check (MAP val bs) = SOME(env,[],goal) /\
        ht_history env /\ ht_proves env [] goal))`;;

let HT_OUTER_CHECKED = prove
 (ht_outer_checked_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let contract = MATCH_MP HT_OUTER_JOIN h in
    let storage = REWRITE_RULE[ht_outer_common;ht_sg_layout;ht_ev_layout;ht_ev_place;ht_suite_layout;
      ht_queue_boot;ht_boot;LET_DEF;LET_END_DEF] (CONJUNCT1 h) in
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_common] h) THEN
    MP_TAC (MATCH_MP HT_OUTER_SOUND (CONJ (hd(CONJUNCTS storage)) contract))) THEN
  REWRITE_TAC[hoare] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPECL (ht_outer_params @ [`whole:(string#term option)list`;`s:x86state`]) HT_OUTER_START) THEN
  ASM_REWRITE_TAC[ht_outer_active] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ht_outer_suffix] THEN EXISTS_TAC `ht_magic` THEN ASM_REWRITE_TAC[ht_magic;LENGTH_APPEND;LENGTH;ARITH];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
