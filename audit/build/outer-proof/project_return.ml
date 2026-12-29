(* The complete System V projection routine. *)
needs "../outer-proof/project_loop.ml";;

let HT_PROJECT_POP_FRAME = prove
 (`!s u. (MAYCHANGE [RIP;RSP;RBX;R12;R13] ,, MAYCHANGE [events]) s u ==>
         read memory u = read memory s /\ read RAX u = read RAX s`,
  REPEAT GEN_TAC THEN HT_READ_FRAME_TAC);;

let HT_PROJECT_LEAVE = prove
 (`!pc stack ra rbx0 h i p cap base tbl masks cache wire named types ts nodes used target t.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_mproject_mc /\ read RIP s = word(pc+326) /\
          read RSP s = word_sub stack (word 24) /\ ht_project_saved stack ra rbx0 h i s /\
          ht_project_result p cap base tbl masks cache wire named types ts nodes used target t s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RBX s = rbx0 /\ read R12 s = h /\ read R13 s = i /\
          ht_project_result p cap base tbl masks cache wire named types ts nodes used target t s)
     (MAYCHANGE [RIP;RSP;RBX;R12;R13] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPEC_ALL HT_PROJECT_RETURN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC (MATCH_MP HT_PROJECT_POP_FRAME th))) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ht_project_result p cap base tbl masks cache wire named types ts nodes used target t s` THEN
  ASM_REWRITE_TAC[ht_project_result;ht_project_live;ht_mstore;ht_dictionary;ht_mmasks;
                  HT_STORAGE;ht_key_reads;ht_heads;ht_cache;READ_COMPONENT_COMPOSE]);;

let ht_project_place = new_definition
 `ht_project_place pc stack p cap base tbl masks cache wire limit <=>
    ht_project_layout pc (word_sub stack (word 24)) p cap base tbl masks cache wire limit /\
    ALL (nonoverlapping (word_sub stack (word 3145776),3145784))
     [(word pc,LENGTH ht_mproject_mc);(p,72);(masks,4*(cap+1));(base,16*cap);
      (tbl,8*(2 EXP 28));(cache,4*(limit+1));(wire,16*limit)]`;;

let ht_project_spec =
 `!pc stack ra rbx0 h i j k p cap base tbl masks names named types nodes ks used target wire ts cache limit t.
    ht_project_place pc stack p cap base tbl masks cache wire limit /\
    ht_dag names types named ts /\ LENGTH ts <= limit /\ used <= LENGTH ts /\ named target t
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mproject_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          ht_close_regs rbx0 h i j k s /\ C_ARGUMENTS [p;word target] s /\
          ht_project_live p cap base tbl masks cache wire named types ts nodes ks used s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h i j k s /\ read RDI s = p /\
          ht_project_result p cap base tbl masks cache wire named types ts nodes used target t s)
     (ht_close_changes stack p cap base tbl masks 3145776 ,,
      MAYCHANGE [memory :> bytes64 (word_add p (word 48))] ,,
      MAYCHANGE [memory :> bytes(cache,4*(limit+1))])`;;


let HT_PROJECT_SUBROUTINE = prove
 (ht_project_spec,
  REWRITE_TAC[ht_close_changes;ht_project_place;ht_project_live;ht_close_regs;
      fst HT_MPROJECT_EXEC;ALL;SOME_FLAGS;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_layout;ht_project_site;
     ht_mclose_place;fst HT_MPROJECT_EXEC;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_project_layout`)) THEN
  REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,
     REWRITE_RULE[ht_project_saved] HT_PROJECT_ENTER)
   [`pc:num`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;`i:int64`;`p:int64`;
    `word target:int64`;`word used:int64`] 1 THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,REWRITE_RULE
    [ht_project_changes;ht_close_changes;ht_project_live;ht_mstore;ht_dictionary;
      ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] HT_PROJECT_RUN)
   [`target - used`;`pc:num`;`word_sub stack (word 24):int64`;`p:int64`;`cap:num`;
    `base:int64`;`tbl:int64`;`masks:int64`;`names:num->string->bool`;
    `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`used:num`;`target:num`;`j:int64`;`k:int64`;`wire:int64`;`ts:int64 list`;
    `cache:int64`;`limit:num`;`t:term`] 2 THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,
    REWRITE_RULE[ht_project_saved] HT_PROJECT_LEAVE)
   [`pc:num`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;`i:int64`;
    `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `cache:int64`;`wire:int64`;`named:num->term->bool`;`types:num->type->bool`;
    `ts:int64 list`;`nodes:num->ht_local->bool`;`used:num`;`target:num`;`t:term`] 3 THEN
  HT_WRAP_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub s (word 24):int64 = word_add (word_sub s (word 3145776)) (word 3145752)`]) THEN
  MONOTONE_MAYCHANGE_TAC);;
