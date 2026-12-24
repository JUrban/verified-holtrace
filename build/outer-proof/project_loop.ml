(* The outer cache loop terminates by the distance to the requested slot. *)
needs "../outer-proof/project_step.ml";;

let ht_project_result = new_definition
 `ht_project_result p cap base tbl masks cache wire named types ts nodes used target t s <=>
    read RAX s = word 0 \/
    ?ns ws. ht_project_live p cap base tbl masks cache wire named types ts ns ws
              (MAX used target) s /\
            ns (val(read RAX s)) (ht_localize t []) /\
            (!i u. nodes i u ==> ns i u)`;;

let ht_project_loop = new_definition
 `ht_project_loop n <=>
   !pc stack p cap base tbl masks names named types nodes ks used target h k wire ts cache limit t.
    ht_project_layout pc stack p cap base tbl masks cache wire limit /\
    ht_dag names types named ts /\ LENGTH ts <= limit /\ used <= LENGTH ts /\
    named target t /\ target - used = n
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mproject_mc /\ read RIP s = word(pc+12) /\
          read RSP s = stack /\ read RDI s = p /\
          read RBX s = word used /\ read R12 s = word target /\ read R14 s = h /\ read R15 s = k /\
          ht_project_live p cap base tbl masks cache wire named types ts nodes ks used s)
     (\s. read RIP s = word(pc+326) /\ read RSP s = stack /\ read RDI s = p /\
          read R14 s = h /\ read R15 s = k /\
          ht_project_result p cap base tbl masks cache wire named types ts nodes used target t s)
     (ht_project_changes stack p cap base tbl masks cache limit)`;;

let HT_PROJECT_MONO = prove
 (`!p cap base tbl masks cache wire named types ts nodes ns used target t s.
    used < target /\ (!i u. nodes i u ==> ns i u) /\
    ht_project_result p cap base tbl masks cache wire named types ts ns (SUC used) target t s
    ==> ht_project_result p cap base tbl masks cache wire named types ts nodes used target t s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_project_result] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[ARITH_RULE `a < b ==> MAX (SUC a) b = MAX a b`] THEN MESON_TAC[]);;

let ht_project_induct_spec =
 `!n. (!m. n = SUC m ==> ht_project_loop m) ==> ht_project_loop n`;;


let ht_iteration = new_definition
 `ht_iteration pc p cap base tbl masks cache wire named types ts nodes used s <=>
    read RIP s = word(pc+326) /\ read RAX s = word 0 \/
    read RIP s = word(pc+12) /\ read RBX s = word(SUC used) /\
    ?ns ws. ht_project_live p cap base tbl masks cache wire named types ts ns ws (SUC used) s /\
            (!i u. nodes i u ==> ns i u)`;;

let ht_project_step_th = REWRITE_RULE[GSYM ht_iteration] HT_PROJECT_STEP;;


let HT_PROJECT_INDUCTION = prove
 (ht_project_induct_spec,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "ih") THEN ONCE_REWRITE_TAC[ht_project_loop] THEN
  REWRITE_TAC[ht_project_changes;ht_close_changes;ht_project_live;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_layout;ht_project_site;
     ht_mclose_place;fst HT_MPROJECT_EXEC;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_project_layout`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_DAG_GRAPH] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_dag`)) THEN
  SUBGOAL_THEN `0 < target /\ target <= LENGTH(ts:int64 list)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (INST_TYPE [`:term`,`:A`] HT_GRAPH_BOUND) THEN
    MAP_EVERY EXISTS_TAC [`ht_key names types`;`named:num->term->bool`;`t:term`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `target < 2 EXP 31 /\ used < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_NEXT)
   [`pc:num`;`word used:int64`;`word target:int64`] 1 THEN
  RULE_ASSUM_TAC (REWRITE_RULE
    [MATCH_MP HT_PROJECT_U32 (ASSUME `used < 2 EXP 31`);
     MATCH_MP HT_PROJECT_U32 (ASSUME `target < 2 EXP 31`)]) THEN
  ASM_CASES_TAC `target <= used` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;
      `tbl:int64`;`masks:int64`;`cache:int64`;`used:num`;`target:num`;`t:term`;`s1:x86state`]
     HT_CACHE_READ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    STRIP_ASSUME_TAC(MATCH_MP HT_PROJECT_U32 (ASSUME `target < 2 EXP 31`)) THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_ANSWER)
     [`pc:num`;`p:int64`;`cache:int64`;`word target:int64`;`word j:int32`] 2 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_project_result] THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`] THEN
    ASM_SIMP_TAC[ht_project_live;ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;
      ht_cache;HT_PROJECT_U32;ARITH_RULE `b <= a ==> MAX a b = a`];ALL_TAC] THEN
  SUBGOAL_THEN `used < target /\ used < LENGTH(ts:int64 list) /\
                SUC used <= LENGTH ts /\ n = SUC(target - SUC used)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `?x:term. named (SUC used) x` (X_CHOOSE_TAC `x:term`) THENL
   [MATCH_MP_TAC HT_GRAPH_TOTAL THEN
    MAP_EVERY EXISTS_TAC [`ht_key names types`;`ts:int64 list`] THEN ASM_REWRITE_TAC[LT_0];ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,REWRITE_RULE
    [ht_project_changes;ht_close_changes;ht_project_live;ht_mstore;ht_dictionary;
      ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] ht_project_step_th)
   [`pc:num`;`stack:int64`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `names:num->string->bool`;`named:num->term->bool`;`types:num->type->bool`;
    `nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`;`word target:int64`;
    `h:int64`;`k:int64`;`wire:int64`;`ts:int64 list`;`cache:int64`;`limit:num`;`x:term`] 2 THEN
  UNDISCH_TAC `ht_iteration pc p cap base tbl masks cache wire named types ts nodes used s2` THEN
  REWRITE_TAC[ht_iteration] THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_project_result];ALL_TAC] THEN
  REMOVE_THEN "ih" (fun th -> ASSUME_TAC(MP (SPEC `target - SUC used` th)
     (ASSUME `n = SUC(target - SUC used)`))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_project_live;ht_mstore;ht_dictionary;ht_mmasks;
                               HT_STORAGE;ht_key_reads;ht_heads;ht_cache]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,REWRITE_RULE
    [ht_project_loop;ht_project_changes;ht_close_changes;ht_project_live;ht_mstore;ht_dictionary;
      ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] (ASSUME `ht_project_loop (target - SUC used)`))
   [`pc:num`;`stack:int64`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `names:num->string->bool`;`named:num->term->bool`;`types:num->type->bool`;
    `ns:num->ht_local->bool`;`ws:int64 list`;`SUC used`;`target:num`;
    `h:int64`;`k:int64`;`wire:int64`;`ts:int64 list`;`cache:int64`;`limit:num`;`t:term`] 3 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_PROJECT_MONO THEN EXISTS_TAC `ns:num->ht_local->bool` THEN ASM_REWRITE_TAC[]);;

let HT_PROJECT_LOOP = prove
 (`!n. ht_project_loop n`,
  INDUCT_TAC THEN MATCH_MP_TAC HT_PROJECT_INDUCTION THEN
  REWRITE_TAC[NOT_SUC;SUC_INJ] THEN ASM_MESON_TAC[]);;

let HT_PROJECT_RUN = REWRITE_RULE[ht_project_loop] HT_PROJECT_LOOP;;
