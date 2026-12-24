(* When the operator of an application has been closed, use its new
   ID and the original operand ID in the second recursive call. *)
needs "../outer-proof/mask_call.ml";;

let ht_mclose_first_spec =
 `!n. ht_mclosing n ==>
   !pc stack ra rbx0 h ii jj k p cap base tbl masks named types nodes ks i f j v d m x id.
    ht_mclose_place pc stack p cap base tbl masks (48*SUC n+16) /\
    ht_codes named /\ ht_codes types /\ named j v /\ 0 < j /\ j < 2 EXP 31 /\
    nodes i f /\ d+n < 2 EXP 31 /\ nodes m x /\
    i < 2 EXP 31 /\ m < 2 EXP 31 /\ id < 2 EXP 31 /\
    ht_morigin named types nodes (HApp (ht_close v d f) (ht_close v d x))
      (ht_mslot j id) (ht_pack 2 i m)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\ read RIP s = word pc /\
          read RSP s = word_sub stack (word 48) /\ ht_close_saved stack rbx0 h ii jj k s /\
          ht_close_regs rbx0 (ht_mslot j id) (word d) (word n) (ht_pack 2 i m) s /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_sub stack (word 48))) s = word(pc+138) /\
          C_ARGUMENTS [p;word i;word j;word d;word n] s /\
          ht_mstore named types nodes ks p cap base tbl masks s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h ii jj k s /\ read RDI s = p /\
          ht_moutput named types nodes (HApp (ht_close v d f) (ht_close v d x)) p cap base tbl masks s)
     (ht_close_changes stack p cap base tbl masks (48*SUC n+16))`;;


let HT_MCLOSE_FIRST = prove
 (ht_mclose_first_spec,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ht_close_changes;ht_close_regs;ht_close_saved;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_MCLOSE_DESCEND) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mclose_place;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL] o
    check (fun th -> is_comb(concl th) && rand(concl th) = `48*SUC n+16`)) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,
    REWRITE_RULE[ht_mclosing;ht_close_regs;ht_close_changes] (ASSUME `ht_mclosing n`))
   [`pc:num`;`word_sub stack (word 48):int64`;`word(pc+138):int64`;
    `rbx0:int64`;`ht_mslot j id`;`word d:int64`;`word n:int64`;`ht_pack 2 i m`;
    `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`i:num`;`f:ht_local`;`j:num`;`v:term`;`d:num`] 1 THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 48)) (word 8):int64 = word_sub s (word 40)`;
    WORD_RULE `word_sub (word_sub s (word 48)) (word(48*n+16)):int64 =
               word_sub s (word(48*SUC n+16))`]) THEN
  UNDISCH_TAC `ht_moutput named types nodes (ht_close v d f) p cap base tbl masks s1` THEN
  REWRITE_TAC[ht_moutput] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `ns:num->ht_local->bool` (X_CHOOSE_THEN `ws:int64 list` STRIP_ASSUME_TAC))) THENL
   [X86_SUBROUTINE_SIM_TAC
     (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,
      REWRITE_RULE[ht_close_regs;ht_close_saved] HT_MCLOSE_FAIL)
     [`pc:num`;`138`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;
      `ii:int64`;`jj:int64`;`k:int64`] 2 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?b. read RAX s1 = word b /\ 0 < b /\ b < 2 EXP 31 /\
                      ns b (ht_close v d f)`
    (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `val(read RAX s1)` THEN REWRITE_TAC[WORD_VAL] THEN
    SUBGOAL_THEN `0 < val(read RAX s1) /\ val(read RAX s1) <= LENGTH(ws:int64 list) /\
                  LENGTH ws <= cap` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ht_mstore named types ns ws p cap base tbl masks s1` THEN
      REWRITE_TAC[ht_mstore;ht_dictionary] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC (INST_TYPE [`:ht_local`,`:A`] HT_GRAPH_BOUND) THEN MAP_EVERY EXISTS_TAC
       [`ht_lkey named types`;`ns:num->ht_local->bool`;`ht_close v d f`] THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `(ns:num->ht_local->bool) m x /\
    ht_takes_child named types ns (HApp (ht_close v d f) (ht_close v d x)) 2 b
     (ht_close v d x)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
    REWRITE_TAC[ht_takes_child;ht_lshape] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_morigin named types ns (HApp (ht_close v d f) (ht_close v d x))
      (ht_mslot j id) (ht_pack 2 i m)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_MORIGIN_EXTEND THEN EXISTS_TAC `nodes:num->ht_local->bool` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,HT_MCLOSE_NEXT)
   [`pc:num`;`stack:int64`;`b:num`;`m:num`;`j:num`;
    `word d:int64`;`word n:int64`;`id:num`;`i:num`] 2 THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,
    REWRITE_RULE[ht_close_regs;ht_close_saved;ht_close_changes;ht_mstore;ht_dictionary;
      ht_mmasks;HT_STORAGE;ht_heads]
      (MATCH_MP (SPEC `n:num` HT_MCLOSE_SECOND) (ASSUME `ht_mclosing n`)))
   [`pc:num`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;`ii:int64`;`jj:int64`;`k:int64`;
    `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `named:num->term->bool`;`types:num->type->bool`;`ns:num->ht_local->bool`;
    `ws:int64 list`;`m:num`;`x:ht_local`;`j:num`;`v:term`;`d:num`;`2`;`b:num`;
    `HApp (ht_close v d f) (ht_close v d x)`;
    `ht_mslot j id`;`word d:int64`;`word n:int64`;`ht_pack 2 i m`] 3 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM ht_moutput] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_MOUTPUT_EXTEND THEN EXISTS_TAC `ns:num->ht_local->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_MOUTPUT_CLOSE THEN MAP_EVERY EXISTS_TAC
     [`f:ht_local`;`i:num`;`v:term`;`d:num`] THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
     `word_sub s (word 48):int64 =
      word_add (word_sub s (word(48*SUC n+16))) (word(48*n+16))`]) THEN MONOTONE_MAYCHANGE_TAC]);;
