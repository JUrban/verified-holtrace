(* Project through the final named ID before entering read-only validation. *)
needs "../outer-proof/projection_keep.ml";;

let ht_precache_mc = define_assert_from_elf "ht_precache_mc" "../precache.o"
 ([0x48;0x8b;0x77;0x48;0x48;0x85;0xf6;0x75;0x03;0x31;0xc0;0xc3;
   0x48;0x81;0xc7;0xd8;0x00;0x00;0x00;0xe8;0x16;0x00;0x00;0x00;
   0x48;0x85;0xc0;0x74;0xec;0x48;0x81;0xef;0xd8;0x00;0x00;0x00;
   0xbe;0x01;0x00;0x00;0x00;0xe9;0xe8;0x02;0x00;0x00]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_mproject_mc))));;

let HT_PRECACHE_EXEC = X86_MK_EXEC_RULE ht_precache_mc;;

let HT_PRECACHE_EMPTY = prove
 (`!pc stack ctx ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_precache_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read (memory :> bytes64 (word_add ctx (word 72))) s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RSI;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PRECACHE_EXEC (1--5) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_precache_enter_spec =
 `!pc stack ctx n.
    0 < n /\ n < 2 EXP 31 /\
    nonoverlapping (word_sub stack (word 8),8) (word pc,LENGTH ht_precache_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_precache_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read RDI s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 72))) s = word n)
     (\s. read RIP s = word(pc+46) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+24) /\
          read RDI s = word_add ctx (word 216) /\ read RSI s = word n)
     (MAYCHANGE [RIP;RSP;RDI;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_sub stack (word 8),8)])`;;

let HT_PRECACHE_ENTER = prove
 (ht_precache_enter_spec,
  REWRITE_TAC[fst HT_PRECACHE_EXEC;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_PROJECT_U32 (ASSUME `n < 2 EXP 31`)) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_PRECACHE_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM VAL_EQ_0;MATCH_MP HT_PROJECT_U32 (ASSUME `n < 2 EXP 31`);
    MATCH_MP (ARITH_RULE `0 < n ==> ~(n = 0)`) (ASSUME `0 < n`)]) THEN
  X86_STEPS_TAC HT_PRECACHE_EXEC [3;4;5] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ht_wrap_frame_tac 8);;

let ht_precache_exit_spec =
 `!pc stack ctx ra result.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_precache_mc /\ read RIP s = word(pc+24) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = word_add ctx (word 216) /\ read RAX s = result)
     (\s. if result = word 0 then
            read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0
          else read RIP s = word(pc+790) /\ read RSP s = stack /\
               read RDI s = ctx /\ read RSI s = word 1)
     (MAYCHANGE [RIP;RSP;RSI;RDI;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_PRECACHE_EXIT = prove
 (ht_precache_exit_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PRECACHE_EXEC [1] THEN ASM_CASES_TAC `result:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_PRECACHE_EXEC (2--4);X86_STEPS_TAC HT_PRECACHE_EXEC (2--5)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y = x`]);;

let ht_precache_out = new_definition
 `ht_precache_out pc stack ctx ra cap base tbl masks cache wire named types ts s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
    read RIP s = word(pc+790) /\ read RSP s = stack /\ read RDI s = ctx /\ read RSI s = word 1 /\
    ?nodes ks. ht_project_live (word_add ctx (word 216)) cap base tbl masks cache wire
                 named types ts nodes ks (LENGTH ts) s`;;

let HT_PRECACHE_FRAME = prove
 (`!s v. (MAYCHANGE [RIP;RSP;RSI;RDI;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s v
       ==> read memory v = read memory s`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN HT_READ_FRAME_TAC);;

let ht_precache_finish_spec =
 `!pc stack ctx ra cap base tbl masks cache wire named types ts nodes used t.
    used <= LENGTH ts ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_precache_mc /\ read RIP s = word(pc+24) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = word_add ctx (word 216) /\
          ht_project_result (word_add ctx (word 216)) cap base tbl masks cache wire
            named types ts nodes used (LENGTH ts) t s)
     (ht_precache_out pc stack ctx ra cap base tbl masks cache wire named types ts)
     (MAYCHANGE [RIP;RSP;RSI;RDI;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_PRECACHE_FINISH = prove
 (ht_precache_finish_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`read RAX s`]
    HT_PRECACHE_EXIT) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "status")
    (fun th -> ASSUME_TAC th THEN ASSUME_TAC (MATCH_MP HT_PRECACHE_FRAME th))) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  REMOVE_THEN "status" MP_TAC THEN COND_CASES_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_precache_out] THEN DISJ2_TAC THEN
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_project_result] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_project_result`)) THEN
  ASM_SIMP_TAC[ARITH_RULE `a <= b ==> MAX a b = b`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ns:num->ht_local->bool`;`ws:int64 list`] THEN
  FIRST_X_ASSUM (MP_TAC o check (fun th -> fst(strip_comb(concl th)) = `ht_project_live`)) THEN
  ASM_REWRITE_TAC[ht_project_live;ht_mstore;ht_dictionary;ht_mmasks;
                  HT_STORAGE;ht_key_reads;ht_heads;ht_cache;READ_COMPONENT_COMPOSE]);;

let ht_precache_place = new_definition
 `ht_precache_place pc stack ctx cap base tbl masks cache wire limit <=>
    let p = word_add ctx (word 216) in
    ht_project_place (pc+46) (word_sub stack (word 8)) p cap base tbl masks cache wire limit /\
    ALL (nonoverlapping (word_sub stack (word 3145784),3145792))
     [(word pc,LENGTH ht_precache_mc);(p,72);(masks,4*(cap+1));(base,16*cap);
      (tbl,8*(2 EXP 28));(cache,4*(limit+1));(wire,16*limit)] /\
    ALL (nonoverlapping (word pc,LENGTH ht_precache_mc))
     [(p,72);(masks,4*(cap+1));(base,16*cap);(tbl,8*(2 EXP 28));(cache,4*(limit+1))]`;;

let ht_precache_spec =
 `!pc stack ctx ra rbx0 h i j k cap base tbl masks names named types nodes ks used wire ts cache limit.
    ht_precache_place pc stack ctx cap base tbl masks cache wire limit /\
    ht_dag names types named ts /\ LENGTH ts <= limit /\ used <= LENGTH ts
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_precache_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          ht_close_regs rbx0 h i j k s /\ read RDI s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 72))) s = word(LENGTH ts) /\
          ht_project_live (word_add ctx (word 216)) cap base tbl masks cache wire
            named types ts nodes ks used s)
     (\s. ht_close_regs rbx0 h i j k s /\
          ht_precache_out pc stack ctx ra cap base tbl masks cache wire named types ts s)
     (ht_close_changes stack (word_add ctx (word 216)) cap base tbl masks 3145784 ,,
      MAYCHANGE [memory :> bytes64 (word_add (word_add ctx (word 216)) (word 48))] ,,
      MAYCHANGE [memory :> bytes(cache,4*(limit+1))])`;;

let HT_PRECACHE = prove
 (ht_precache_spec,
  REWRITE_TAC[ht_close_changes;ht_precache_place;LET_DEF;LET_END_DEF;ht_project_live;
      ht_close_regs;fst HT_PRECACHE_EXEC;ALL;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_place;ht_project_layout;
     ht_project_site;ht_mclose_place;fst HT_MPROJECT_EXEC;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_project_place`)) THEN
  REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] THEN
  ASM_CASES_TAC `LENGTH(ts:int64 list) = 0` THENL
   [ENSURES_INIT_TAC "s0" THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_precache_mc,HT_PRECACHE_EXEC,0,ht_precache_mc,HT_PRECACHE_EMPTY)
     [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`] 1 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_precache_out];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < LENGTH(ts:int64 list) /\ LENGTH ts < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `?t:term. named (LENGTH(ts:int64 list)) t` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (INST_TYPE [`:term`,`:A`] HT_GRAPH_TOTAL) THEN
    MAP_EVERY EXISTS_TAC [`ht_key names types`;`ts:int64 list`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[HT_DAG_GRAPH];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_precache_mc,HT_PRECACHE_EXEC,0,ht_precache_mc,HT_PRECACHE_ENTER)
   [`pc:num`;`stack:int64`;`ctx:int64`;`LENGTH(ts:int64 list)`] 1 THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_precache_mc,HT_PRECACHE_EXEC,46,ht_mproject_mc,REWRITE_RULE
    [ht_close_regs;ht_close_changes;ht_project_live;ht_mstore;ht_dictionary;
      ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] HT_PROJECT_SUBROUTINE)
   [`pc+46`;`word_sub stack (word 8):int64`;`word(pc+24):int64`;
    `rbx0:int64`;`h:int64`;`i:int64`;`j:int64`;`k:int64`;`word_add ctx (word 216):int64`;
    `cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;`names:num->string->bool`;
    `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`used:num`;`LENGTH(ts:int64 list)`;`wire:int64`;`ts:int64 list`;
    `cache:int64`;`limit:num`;`t:term`] 2 THEN
  HT_PAIR_STACK_TAC THENL
   [RULE_ASSUM_TAC (CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_precache_mc,HT_PRECACHE_EXEC,0,ht_precache_mc,HT_PRECACHE_FINISH)
   [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`cap:num`;`base:int64`;`tbl:int64`;
    `masks:int64`;`cache:int64`;`wire:int64`;`named:num->term->bool`;
    `types:num->type->bool`;`ts:int64 list`;`nodes:num->ht_local->bool`;
    `used:num`;`t:term`] 3 THEN
  HT_WRAP_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub s (word 8):int64 = word_add (word_sub s (word 3145784)) (word 3145776)`]) THEN
  MONOTONE_MAYCHANGE_TAC);;
