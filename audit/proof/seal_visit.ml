(* The visit bound is an execution counter. Success, under any bound,
   discharges every pending job. *)
needs "../../proof/seal_branch.ml";;

let HT_SEAL_KEYS = prove
 (`!nb tb mb names types nodes s. ht_goal_graph nb tb mb names types nodes s ==>
    (!i tm. nodes (val i) tm ==> ht_key names types nodes (read (memory :> bytes64 (ht_key_addr mb i)) s) tm) /\
    (!i ty. types (val i) ty ==> ht_tykey names types (read (memory :> bytes64 (ht_key_addr tb i)) s) ty)`,
  REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_GRAPH_FETCH THENL
   [MAP_EVERY EXISTS_TAC [`ts:int64 list`;`i:int64`;`mb:int64`;`s:x86state`];
    MAP_EVERY EXISTS_TAC [`ks:int64 list`;`i:int64`;`tb:int64`;`s:x86state`]] THEN ASM_REWRITE_TAC[]);;

let HT_SEAL_THREE = prove
 (`~(word 0:int64 = word 3) /\ ~(word 1:int64 = word 3) /\ ~(word 2:int64 = word 3)`,
  CONV_TAC WORD_REDUCE_CONV);;

let ht_seal_fetch_spec =
 `!pc stack nb tb mb names types nodes fuel marks todo k i j.
    ht_seal_visit pc stack nb tb mb names types nodes fuel /\
    ht_seal_ref types nodes k i j /\ ~(k = word 3) ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+55) /\ read R9 s = k /\ read R8 s = i)
     (ht_seal_post pc (ht_seal_ok marks (CONS j todo))) (ht_poly_keep stack)`;;

let ht_seal_fetch k node th =
  let x = if node then `read (memory :> bytes64 (ht_key_addr mb i)) s`
                  else `read (memory :> bytes64 (ht_key_addr tb i)) s` in
  HT_CHAIN_TAC(REWRITE_RULE[HT_SEAL_KINDS]
   (SPECL [`pc:num`;`tb:int64`;`mb:int64`;k;`i:int64`;x] HT_SEAL_LOAD)) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN ht_seal_ro_step `s:x86state` `t:x86state` THEN
  MP_TAC(SPECL (ht_seal_args @ [`i:int64`;x;if node then `a:term` else `a:type`]) th) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ht_seal_lift `t:x86state`];;

let HT_SEAL_FETCH = prove
 (ht_seal_fetch_spec,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `j:ht_seal_job` (cases "ht_seal_job")) THEN
  REWRITE_TAC[ht_seal_ref] THEN STRIP_TAC THEN TRY (UNDISCH_TAC `~(k:int64 = word 3)` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  FIRST_X_ASSUM (fun h -> if lhand(concl h) = `k:int64` then SUBST_ALL_TAC h else failwith "kind") THEN
  ht_seal_start THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_KEYS) THENL
   [ht_seal_fetch `word 0:int64` true HT_SEAL_TM_STEP;
    ht_seal_fetch `word 1:int64` false HT_SEAL_TY1;
    ht_seal_fetch `word 2:int64` false HT_SEAL_TY2]);;

let ht_seal_step_spec =
 `!pc stack nb tb mb names types nodes fuel.
   (~(fuel = word 0) ==> ht_seal_visit pc stack nb tb mb names types nodes (word_sub fuel (word 1))) ==>
   ht_seal_visit pc stack nb tb mb names types nodes fuel`;;

let HT_SEAL_STEP = prove
 (ht_seal_step_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "prev") THEN GEN_REWRITE_TAC I [ht_seal_visit] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ht_seal_start THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_seal_next]) THEN
  ASM_CASES_TAC `fuel:int64 = word 0` THENL
   [HT_CHAIN_TAC(SPEC `pc:num` HT_SEAL_ZERO) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ht_seal_ro_step `s:x86state` `t:x86state` THEN ht_seal_bad;ALL_TAC] THEN
  REMOVE_THEN "prev" (fun ih -> FIRST_ASSUM (ASSUME_TAC o MP ih)) THEN
  MP_TAC(SPECL [`pc:num`;`k:int64`;`fuel:int64`] HT_SEAL_TICK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_TICK_KEEP)) THEN ht_poly_static `s:x86state` `t:x86state` THEN
  SUBGOAL_THEN `ht_seal_state pc stack nb tb mb names types nodes marks todo t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SEAL_MOVE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `k:int64 = word 3` THENL
   [FIRST_ASSUM (fun h -> HT_CHAIN_TAC (SPECL ht_seal_lists
         (REWRITE_RULE[ht_seal_done] (MATCH_MP HT_SEAL_DONE h)))) THENL
     [ASM_REWRITE_TAC[];ht_seal_lift `t:x86state`] THEN
    UNDISCH_TAC `ht_seal_ref types nodes k i j` THEN
    STRUCT_CASES_TAC (ISPEC `j:ht_seal_job` (cases "ht_seal_job")) THEN
    ASM_REWRITE_TAC[ht_seal_ref;HT_SEAL_TERMS] THEN CONV_TAC WORD_REDUCE_CONV;
    MP_TAC(SPECL (ht_seal_params @ [`word_sub (fuel:int64) (word 1)`] @ ht_seal_lists @
       [`k:int64`;`i:int64`;`j:ht_seal_job`]) HT_SEAL_FETCH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[];ht_seal_lift `t:x86state`]]);;

let HT_SEAL_VISITS = prove
 (`!pc stack nb tb mb names types nodes n.
      ht_seal_visit pc stack nb tb mb names types nodes (word n)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  MATCH_MP_TAC HT_SEAL_STEP THEN ASM_REWRITE_TAC[ADD1;WORD_RULE
    `word_sub (word(n + 1)) (word 1):int64 = word n`]);;
