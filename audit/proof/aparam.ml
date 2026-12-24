(* The only semantic inputs are the decoded name rows and a valid
   predicate slot. Both directions of variable coverage are checked. *)
needs "../../proof/aparam_calls.ml";;

let ht_pa_result = new_definition
 `ht_pa_result stack ra j r layout prior old tys tms vs p s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    read RBP s = word j /\ read R14 s = r /\
    (read RAX s = word 0 \/ read RAX s = word 1 /\
     ht_parameters vs p /\ ht_closed_rhs p /\
     ht_known (ht_add_graph prior (val(read R11 s)) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s)`;;

let ht_aparam_spec =
 `!pc stack ra arr layout prior old tys tms a xs vs row j r p.
    ht_pa_site pc stack arr layout a xs row (LENGTH vs) /\ ht_slot tms j p /\ LENGTH tms < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_aparam_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = FST layout /\ read RBP s = word j /\ read R14 s = r /\ read RDI s = arr /\
          read R12 s = word(LENGTH vs) /\ read R13 s = row /\
          ht_known prior old layout tys tms s /\ ht_ds_rows a xs vs row s)
     (ht_pa_result stack ra j r layout prior old tys tms vs p)
     (ht_pa_frame layout stack arr (LENGTH vs))`;;

let ht_pa_done t =
  MATCH_MP_TAC HT_PA_TRANS THEN EXISTS_TAC t THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_PA_STATIC THEN ASM_REWRITE_TAC[];;

let ht_pa_exit =
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_PA_RETURN_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_pa_result];;

let HT_APARAM_MACHINE = prove
 (ht_aparam_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALLPAIRS;ALL] o GEN_REWRITE_RULE I [ht_pa_site]) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`word j:int64`,`j:int64`] (SPEC_ALL HT_PA_INTERN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_pa_code `t:x86state` THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ht_av_answer;
     WORD_RULE `word_add (word_sub (x:int64) (word 24)) (word 8) = word_sub x (word 16)`]
     (check (fun th -> fst(strip_comb(concl th)) = `ht_av_answer`) h)))) THEN
  ASM_CASES_TAC `read RAX t = word 0` THENL
   [HT_CHAIN_TAC(INST [`word j:int64`,`j:int64`] (SPEC_ALL HT_PA_FAIL)) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[ht_pa_saved]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ht_pa_exit THEN ht_pa_done `t:x86state`;ALL_TAC] THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o
    check (is_disj o concl)) THEN
  MP_TAC(INST [`read RAX t`,`i:int64`] (SPEC_ALL HT_PA_COVER)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_pa_frame;ht_claim_regs]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_pa_frame layout stack arr (LENGTH(vs:string list)) s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_PA_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_pa_code `u:x86state` THEN
  HT_CHAIN_TAC(INST [`word j:int64`,`j:int64`;`read RAX t`,`i:int64`;`read RAX u`,`v:int64`]
    (SPEC_ALL HT_PA_RETURN)) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_pa_saved]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_pa_exit THEN CONJ_TAC THENL [ALL_TAC;ht_pa_done `u:x86state`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ac_flag]) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MP_TAC(SPEC_ALL HT_AC_PARAMETERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;
