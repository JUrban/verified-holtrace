(* The success exit guarantees every remaining obligation. A failure
   can be lifted through any of the continuations without extra premises. *)
needs "../../proof/seal_record.ml";;

let ht_seal_post = new_definition
 `ht_seal_post pc prop t <=>
    read RIP t = word(pc+408) \/ read RIP t = word(pc+411) /\ prop`;;

let ht_seal_done = new_definition
 `ht_seal_done pc stack nb tb mb names types nodes fuel bound <=>
    !marks todo. ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          ht_jobs_work todo <= bound /\ read RBP s = fuel /\ read RIP s = word(pc+384))
     (ht_seal_post pc (ht_seal_ok marks todo)) (ht_poly_keep stack)`;;

let ht_seal_visit = new_definition
 `ht_seal_visit pc stack nb tb mb names types nodes fuel bound <=>
    !marks todo k i j. ht_seal_ref types nodes k i j ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          ht_jobs_work (CONS j todo) <= bound /\ read RBP s = fuel /\ ht_seal_next pc k i s)
     (ht_seal_post pc (ht_seal_ok marks (CONS j todo))) (ht_poly_keep stack)`;;

let HT_SEAL_LIFT = prove
 (`!pc stack s t u p q.
    ht_seal_post pc p u /\ ht_poly_keep stack t u /\ ht_poly_keep stack s t /\ (p ==> q)
    ==> eventually x86 (\v. ht_seal_post pc q v /\ ht_poly_keep stack s v) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seal_post] THEN DISCH_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_MESON_TAC[HT_POLY_JOIN]);;

let ht_seal_params =
 [`pc:num`;`stack:int64`;`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
  `types:num->type->bool`;`nodes:num->term->bool`];;

let ht_seal_lists = [`marks:ht_seal_job list`;`todo:ht_seal_job list`];;

let ht_seal_facts marks todo st =
  let h = REWRITE_RULE[ht_seal_state] (ASSUME
   (list_mk_comb(`ht_seal_state`,ht_seal_params @ [marks;todo;st]))) in
  let site = CONJUNCT1 h in
  STRIP_ASSUME_TAC h THEN STRIP_ASSUME_TAC (MATCH_MP HT_SEAL_READ site) THEN
  ASSUME_TAC (CONJUNCT1(REWRITE_RULE[ht_seal_site] site));;

let ht_seal_start =
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_seal_facts (hd ht_seal_lists) (last ht_seal_lists) `s:x86state`;;

let ht_seal_lift from =
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    let prop = rand(rator(concl th)) in
    MATCH_MP_TAC HT_SEAL_LIFT THEN MAP_EVERY EXISTS_TAC [from;prop] THEN ASSUME_TAC th)
     ASSUME_TAC) THEN ASM_REWRITE_TAC[];;

let ht_seal_bad =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_seal_post];;

let ht_seal_done_spec =
 `!pc stack nb tb mb names types nodes fuel bound.
    ht_seal_visit pc stack nb tb mb names types nodes fuel bound ==>
    ht_seal_done pc stack nb tb mb names types nodes fuel bound`;;

let HT_SEAL_DONE = prove
 (ht_seal_done_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seal_visit;ht_seal_done] THEN DISCH_THEN(LABEL_TAC "visit") THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `todo:ht_seal_job list` list_CASES) THENL
   [REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    ht_seal_facts (hd ht_seal_lists) `[]:ht_seal_job list` `s:x86state` THEN
    HT_CHAIN_TAC(SPEC `pc:num` HT_SEAL_END) THENL [ASM_REWRITE_TAC[LENGTH];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> ASSUME_TAC(SPEC `stack:int64` (MATCH_MP HT_POLY_SAVED (MATCH_MP HT_SEAL_SAVE th))))) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_seal_post;ht_seal_ok];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_seal_facts (hd ht_seal_lists) `CONS (h:ht_seal_job) t` `s:x86state` THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_SEAL_STORE;LENGTH]) THEN
  let i = `read (bytes64 (ht_cell (ht_visit_area stack) (LENGTH(t:ht_seal_job list)))) (read memory s)` in
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(t:ht_seal_job list)`;i] HT_SEAL_POP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_POP_KEEP)) THEN ht_poly_static `s:x86state` `u:x86state` THEN
  REMOVE_THEN "visit" (MP_TAC o SPECL [`marks:ht_seal_job list`;`t:ht_seal_job list`;
      mk_comb(mk_comb(`word_ushr:int64->num->int64`,i),`32`);mk_comb(`ht_seal_id`,i);`h:ht_seal_job`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_seal_state] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_SEAL_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ASM_ARITH_TAC];
    ht_seal_lift `u:x86state`]);;
