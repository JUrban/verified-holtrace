(* The combined zero-count comparison covers the slot save, both calls
   and the restoring pop. Its footprint fits the pinned matcher frame. *)
needs "../../proof/flex_parts.ml";;

let ht_fz_compare_spec =
 `!intro pc entry stack ctx pin nb tb mb ptr names types nodes tms i tm name env.
    ht_slot tms i tm ==>
    ensures x86
     (\s. ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr [] names types nodes tms s /\
          ht_fz_more intro stack ctx pin name env tms names types nodes s /\
          read RIP s = word(pc + (if intro then 502 else 631)) /\ read RSP s = stack /\
          read RBX s = ctx /\ read RAX s = word i /\ (intro ==> read R15 s = pin))
     (\s. read RSP s = stack /\ read R14 s = word i /\
          (read RIP s = word(pc+737) \/
           read RIP s = word(pc + (if intro then 523 else 655)) /\ ht_fx_valid intro env name tm))
     (ht_oc_saved stack)`;;

let HT_FZ_COMPARE = prove
 (ht_fz_compare_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (tl(CONJUNCTS(REWRITE_RULE[ht_oc_ready;ALL]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_oc_ready`) h))))) THEN
  FIRST_ASSUM (MP_TAC o SPEC `s:x86state`) THEN ANTS_TAC THENL [REWRITE_TAC[ht_protected];STRIP_TAC] THEN
  MP_TAC(SPECL [`intro:bool`;`pc:num`;`stack:int64`;`ctx:int64`;`pin:int64`;`i:num`;`word 0:int64`] HT_OC_PUSH) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_OC_TOP THEN
    ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[LENGTH] THEN COND_CASES_TAC THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[] h))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_PUSH_KEEP) THEN
  let ra = `word(pc+(if intro then 512 else 648)):int64` in
  MP_TAC(SPECL [`intro:bool`;`pc:num`;`entry:num`;`stack:int64`;`ctx:int64`;`pin:int64`;
    `nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`;`names:num->string->bool`;`types:num->type->bool`;
    `nodes:num->term->bool`;`tms:term list`;`name:string`;`env:(string#term)list`;`s:x86state`;`t:x86state`;
    ra;`i:num`;`tm:term`] HT_FZ_SITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [`intro:bool`;`pc+2497`;`word_sub stack (word 16):int64`;ra;`ctx:int64`;
    `ht_fz_pin intro pin`;`p:int64`;`xs:byte list`;`i:num`;`tm:term`;`nb:int64`;`tb:int64`;`mb:int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;`symbols:int64`;
    `nc:num`;`env:(string#term)list`;`tms:term list`;`name:string`] HT_FX_DYNAMIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN ASM_ARITH_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[GSYM HT_FZ_PIN;GSYM ht_oc_pin;GSYM ADD_ASSOC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[
      WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`] h)))
    (ASSUME_TAC o MATCH_MP HT_FZ_SAVED)) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_om_saved] (check (fun th ->
    fst(strip_comb(concl th)) = `ht_om_saved`) h))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_RESTORE) THEN
  SUBGOAL_THEN `ht_protected [(ht_oc_area stack,3146120)] s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `ht_protected [(ht_oc_area stack,3146120)] s u`)
    o SPEC `u:x86state`) THEN
  HT_CHAIN_TAC(SPECL [`intro:bool`;`pc:num`;`stack:int64`;`i:num`;`read RAX u`] HT_OC_POP) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_oc_saved stack s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OC_SAVED THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN ASM_MESON_TAC[]);;
