(* In the mention walk both kinds of forks put one task on the
   physical stack. Their combined work decreases even for Abs. *)
needs "../../proof/mention_step.ml";;

let ht_mn_reject =
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> ASSUME_TAC(SPEC `stack:int64` (MATCH_MP HT_POLY_SAVED (MATCH_MP HT_SEAL_SAVE th))))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_mn_post];;

let ht_mn_split_spec =
 `!pc stack nb tb mb names types nodes x prop q fuel bound todo k w l r.
    ht_mn_visit pc stack nb tb mb names types nodes x prop q fuel bound /\ val k < 2 EXP 32 /\
    ht_mn_task types nodes x prop k (ht_hi31 w) l /\
    ht_mn_task types nodes x prop k (ht_lo31 w) r /\
    ht_jobs_work (CONS r (CONS l todo)) <= bound ==>
    ensures x86
     (\s. ht_mn_state pc stack nb tb mb names types nodes x prop q todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+94) /\ read R9 s = k /\ read R10 s = w)
     (ht_mn_post pc prop) (ht_poly_keep stack)`;;

let HT_MN_SPLIT = prove
 (ht_mn_split_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "visit" o REWRITE_RULE[ht_mn_visit])
      STRIP_ASSUME_TAC) THEN ht_mn_start_tac `todo:ht_seal_job list` THEN
  ASM_CASES_TAC `LENGTH(todo:ht_seal_job list) < 3072` THENL
   [ALL_TAC;HT_CHAIN_TAC(SPEC `pc:num` HT_MN_FULL) THENL
     [SUBGOAL_THEN `LENGTH(todo:ht_seal_job list) = 3072` ASSUME_TAC THENL
       [ASM_ARITH_TAC;ASM_REWRITE_TAC[]];ht_mn_reject]] THEN
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(todo:ht_seal_job list)`;
               `k:int64`;`w:int64`] HT_MN_PAIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ht_cell] THEN
    UNDISCH_TAC `nonoverlapping (word pc:int64,153) (ht_visit_area stack,49152)` THEN
    SPEC_TAC(`ht_visit_area stack`,`a:int64`) THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_mn_params @ [`todo:ht_seal_job list`;`s:x86state`;`t:x86state`;`k:int64`;
                               `ht_hi31 w`;`l:ht_seal_job`]) HT_MN_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HT_SEAL_FIELDS];STRIP_TAC] THEN
  REMOVE_THEN "visit" (MP_TAC o SPECL [`CONS (l:ht_seal_job) todo`;`k:int64`;`ht_lo31 w`;`r:ht_seal_job`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ht_mn_lift]);;

let ht_mn_pop_spec =
 `!pc stack nb tb mb names types nodes x prop q fuel bound todo.
    ht_mn_visit pc stack nb tb mb names types nodes x prop q fuel bound ==>
    ensures x86
     (\s. ht_mn_state pc stack nb tb mb names types nodes x prop q todo s /\
          ht_jobs_work todo <= bound /\ read RBP s = fuel /\ read RIP s = word(pc+56))
     (ht_mn_post pc prop) (ht_poly_keep stack)`;;

let HT_MN_RESUME = prove
 (ht_mn_pop_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "visit" o REWRITE_RULE[ht_mn_visit]) THEN
  STRUCT_CASES_TAC (ISPEC `todo:ht_seal_job list` list_CASES) THENL
   [ht_mn_start_tac `[]:ht_seal_job list` THEN
    HT_CHAIN_TAC(SPEC `pc:num` HT_MN_END) THENL [ASM_REWRITE_TAC[LENGTH];ht_mn_reject];
    ALL_TAC] THEN
  ht_mn_start_tac `CONS (h:ht_seal_job) t` THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_SEAL_STORE;LENGTH;ALL]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  let i = `read (bytes64 (ht_cell (ht_visit_area stack) (LENGTH(t:ht_seal_job list)))) (read memory s)` in
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(t:ht_seal_job list)`;i] HT_MN_POP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_POP_KEEP)) THEN ht_poly_static `s:x86state` `u:x86state` THEN
  REMOVE_THEN "visit" (MP_TAC o SPECL [`t:ht_seal_job list`;
      mk_comb(mk_comb(`word_ushr:int64->num->int64`,i),`32`);mk_comb(`ht_seal_id`,i);`h:ht_seal_job`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ht_mn_task];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_mn_state] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_MN_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ASM_ARITH_TAC];
    X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_POLY_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;

let ht_mn_step_spec =
 `!pc stack nb tb mb names types nodes x prop q bound.
    (!k. k < bound ==> !rb. ht_mn_visit pc stack nb tb mb names types nodes x prop q rb k)
    ==> !fuel. ht_mn_visit pc stack nb tb mb names types nodes x prop q fuel bound`;;

let HT_MN_STEP = prove
 (ht_mn_step_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "prev") THEN GEN_TAC THEN GEN_REWRITE_TAC I [ht_mn_visit] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ht_mn_start_tac `todo:ht_seal_job list` THEN
  MP_TAC(SPECL [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`x:string`;`prop:bool`;`q:int64`;
      `k:int64`;`i:int64`;`j:ht_seal_job`;`s:x86state`] HT_MN_KEY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ABBREV_TAC `w = read (memory :> bytes64 (ht_key_addr (if k:int64 = word 0 then mb else tb) i)) s` THEN
  STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`tb:int64`;`mb:int64`;`q:int64`;`fuel:int64`;`k:int64`;
                      `i:int64`;`w:int64`] HT_MN_FETCH) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HT_MN_FETCHED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_CASES_TAC `fuel:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_mn_post];ALL_TAC] THEN
  SUBGOAL_THEN `ht_jobs_work todo <= bound - 1 /\ 0 < bound` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `j:ht_seal_job` HT_JOB_WORK_POS) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_jobs_work]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REMOVE_THEN "prev" (fun ih -> ASSUME_TAC(SPEC `ht_decl_after fuel`
    (MP (SPEC `bound - 1` ih) (MATCH_MP (ARITH_RULE `0 < n ==> n - 1 < n`)
      (ASSUME `0 < bound`))))) THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_mn_post] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `ht_mn_key types nodes x prop k w j` THEN REWRITE_TAC[ht_mn_key] THEN
  ASM_CASES_TAC `ival (w:int64) < &0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL (ht_mn_params @ [`ht_decl_after fuel`;`bound - 1`;`todo:ht_seal_job list`;
        `k:int64`;`w:int64`;`l:ht_seal_job`;`r:ht_seal_job`]) HT_MN_SPLIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ht_seal_work_tac;DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ht_mn_lift];
    ALL_TAC] THEN
  ASM_CASES_TAC `k:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [STRIP_TAC THEN
    FIRST_ASSUM (MP_TAC o SPECL [`todo:ht_seal_job list`;`word 1:int64`;`ht_lo31 w`;`r:ht_seal_job`] o
       GEN_REWRITE_RULE I [ht_mn_visit]);
    MP_TAC(SPECL (ht_mn_params @ [`ht_decl_after fuel`;`bound - 1`;`todo:ht_seal_job list`])
      HT_MN_RESUME)] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[] THEN ht_seal_work_tac;ht_mn_lift]));;

let HT_MN_VISITS = prove
 (`!pc stack nb tb mb names types nodes x prop q bound fuel.
      ht_mn_visit pc stack nb tb mb names types nodes x prop q fuel bound`,
  MAP_EVERY X_GEN_TAC ht_mn_params THEN MATCH_MP_TAC num_WF THEN
  MATCH_ACCEPT_TAC (SPECL ht_mn_params HT_MN_STEP));;
