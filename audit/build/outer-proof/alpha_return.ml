(* The complete System V alpha comparison. *)
needs "../outer-proof/alpha_result.ml";;

let HT_ALPHA_SORT = prove
 (`!named i j t u.
     (named:num->term->bool) i t /\ named j u
     ==> ?x z. named (MIN i j) x /\ named (MAX i j) z /\ (ACONV x z <=> ACONV t u)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i < j:num` THEN
  ASM_SIMP_TAC[GSYM HT_LOCAL_ACONV;ARITH_RULE `i<j ==> MIN i j=i /\ MAX i j=j`;
    ARITH_RULE `~(i<j) ==> MIN i j=j /\ MAX i j=i`] THEN ASM_MESON_TAC[]);;

let ht_alpha_place = new_definition
 `ht_alpha_place pc stack p cap base tbl masks cache wire limit <=>
    ht_project_place (pc+49) (word_sub stack (word 16)) p cap base tbl masks cache wire limit /\
    ALL (nonoverlapping (word_sub stack (word 3145792),3145800))
     [(word pc,LENGTH ht_alpha_mc);(p,72);(masks,4*(cap+1));(base,16*cap);
      (tbl,8*(2 EXP 28));(cache,4*(limit+1));(wire,16*limit)] /\
    ALL (nonoverlapping (word pc,LENGTH ht_alpha_mc))
     [(p,72);(masks,4*(cap+1));(base,16*cap);(tbl,8*(2 EXP 28));(cache,4*(limit+1))]`;;

let ht_alpha_spec =
 `!pc stack ra rbx0 h ii jj k p cap base tbl masks names named types nodes ks used i j wire ts cache limit t u.
    ht_alpha_place pc stack p cap base tbl masks cache wire limit /\
    ht_dag names types named ts /\ LENGTH ts <= limit /\ used <= LENGTH ts /\
    named i t /\ named j u
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_alpha_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          ht_close_regs rbx0 h ii jj k s /\ C_ARGUMENTS [p;word i;word j] s /\
          ht_project_live p cap base tbl masks cache wire named types ts nodes ks used s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h ii jj k s /\ read RDI s = p /\
          ht_alpha_result p cap base tbl masks cache wire named types ts nodes used t u
                          (read RAX s) s)
     (ht_close_changes stack p cap base tbl masks 3145792 ,,
      MAYCHANGE [memory :> bytes64 (word_add p (word 48))] ,,
      MAYCHANGE [memory :> bytes(cache,4*(limit+1))])`;;

let HT_ALPHA_SUBROUTINE = prove
 (ht_alpha_spec,
  REWRITE_TAC[ht_close_changes;ht_alpha_place;ht_project_live;ht_close_regs;
      fst HT_ALPHA_EXEC;ALL;SOME_FLAGS;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_place;ht_project_layout;
     ht_project_site;ht_mclose_place;fst HT_MPROJECT_EXEC;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_project_place`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_DAG_GRAPH] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_dag`)) THEN
  SUBGOAL_THEN `0 < i /\ i <= LENGTH(ts:int64 list)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (INST_TYPE [`:term`,`:A`] HT_GRAPH_BOUND) THEN
    MAP_EVERY EXISTS_TAC [`ht_key names types`;`named:num->term->bool`;`t:term`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `0 < j /\ j <= LENGTH(ts:int64 list)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (INST_TYPE [`:term`,`:A`] HT_GRAPH_BOUND) THEN
    MAP_EVERY EXISTS_TAC [`ht_key names types`;`named:num->term->bool`;`u:term`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `i < 2 EXP 31 /\ j < 2 EXP 31 /\ 0 < MIN i j /\
    MIN i j <= MAX i j /\ MAX i j <= LENGTH(ts:int64 list) /\ MIN i j < 2 EXP 31`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] THEN
  ASM_CASES_TAC `i = j:num` THENL
   [MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `named:num->term->bool`;`ts:int64 list`;`i:num`;`j:num`;`t:term`;`u:term`]
      HT_DAG_EQUALITY) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_alpha_mc,HT_ALPHA_EXEC,0,ht_alpha_mc,HT_ALPHA_SAME)
     [`pc:num`;`stack:int64`;`ra:int64`;`word j:int64`] 1 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_alpha_result;GSYM HT_LOCAL_ACONV] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
       [`nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`] THEN
      ASM_REWRITE_TAC[ht_project_live;ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;
                      ht_heads;ht_cache;LE_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`named:num->term->bool`;`i:num`;`j:num`;`t:term`;`u:term`] HT_ALPHA_SORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:term`
    (X_CHOOSE_THEN `z:term` STRIP_ASSUME_TAC)) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_alpha_mc,HT_ALPHA_EXEC,0,ht_alpha_mc,HT_ALPHA_ORDER)
   [`pc:num`;`stack:int64`;`i:num`;`j:num`] 1 THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_alpha_mc,HT_ALPHA_EXEC,49,ht_mproject_mc,REWRITE_RULE
    [ht_close_regs;ht_close_changes;ht_project_live;ht_mstore;ht_dictionary;
      ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] HT_PROJECT_SUBROUTINE)
   [`pc+49`;`word_sub stack (word 16):int64`;`word(pc+22):int64`;
    `rbx0:int64`;`h:int64`;`ii:int64`;`jj:int64`;`k:int64`;`p:int64`;`cap:num`;
    `base:int64`;`tbl:int64`;`masks:int64`;`names:num->string->bool`;
    `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`used:num`;`MAX i j`;`wire:int64`;`ts:int64 list`;
    `cache:int64`;`limit:num`;`z:term`] 2 THEN
  HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_alpha_mc,HT_ALPHA_EXEC,0,ht_alpha_mc,HT_ALPHA_END)
   [`pc:num`;`stack:int64`;`ra:int64`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;
    `masks:int64`;`cache:int64`;`wire:int64`;`named:num->term->bool`;
    `types:num->type->bool`;`ts:int64 list`;`nodes:num->ht_local->bool`;
    `used:num`;`MIN i j`;`MAX i j`;`x:term`;`z:term`] 3 THEN
  HT_WRAP_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ht_alpha_result p cap base tbl masks cache wire named types ts nodes used x z
                 (read RAX s3) s3` THEN ASM_REWRITE_TAC[ht_alpha_result];
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
      `word_sub s (word 16):int64 = word_add (word_sub s (word 3145792)) (word 3145776)`]) THEN
    MONOTONE_MAYCHANGE_TAC]);;
