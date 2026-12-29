(* The recursive interface carries a projected-store extension through
   the hardware return. Saved registers are explicit on both sides. *)
needs "../outer-proof/close_join.ml";;

let ht_close_return_spec =
 `!pc stack ra rbx0 h i j k p cap base tbl masks named types nodes t.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word(pc+215) /\
          read RSP s = word_sub stack (word 40) /\ ht_close_saved stack rbx0 h i j k s /\
          read (memory :> bytes64 stack) s = ra /\
          ht_loutput named types nodes t p cap base tbl masks s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h i j k s /\
          ht_loutput named types nodes t p cap base tbl masks s)
     (MAYCHANGE [RIP;RSP;RBX;R12;R13;R14;R15] ,, MAYCHANGE [events])`;;

let HT_CLOSE_POP_FRAME = prove
 (`!s u. (MAYCHANGE [RIP;RSP;RBX;R12;R13;R14;R15] ,, MAYCHANGE [events]) s u ==>
         read memory u = read memory s /\ read RAX u = read RAX s`,
  REPEAT GEN_TAC THEN HT_READ_FRAME_TAC);;

let HT_CLOSE_RETURN = prove
 (ht_close_return_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPEC_ALL HT_CLOSE_POP) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC (MATCH_MP HT_CLOSE_POP_FRAME th))) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ht_loutput named types nodes t p cap base tbl masks s` THEN
  ASM_REWRITE_TAC[ht_loutput;ht_lstore;ht_dictionary;ht_lmasks;HT_STORAGE;ht_heads;
                  READ_COMPONENT_COMPOSE]);;


let HT_LOUTPUT_EXTEND = prove
 (`!named types nodes ns t p cap base tbl masks s.
    (!i x. nodes i x ==> ns i x) /\ ht_loutput named types ns t p cap base tbl masks s
    ==> ht_loutput named types nodes t p cap base tbl masks s`,
  REWRITE_TAC[ht_loutput] THEN MESON_TAC[]);;

let ht_close_after_spec =
 `!pc stack ra rbx0 h i j k p cap base tbl masks named types nodes ks t tag a b.
    ht_close_place pc stack p cap base tbl masks 64 /\
    ht_codes named /\ ht_codes types /\
    (tag = 2 \/ tag = 3) /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\ 0 < b /\
    ht_lshape named types nodes t tag a b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word(pc+176) /\
          read RSP s = word_sub stack (word 40) /\ ht_close_saved stack rbx0 h i j k s /\
          read (memory :> bytes64 stack) s = ra /\
          read RDI s = p /\ read RAX s = word b /\ read RBX s = ht_close_top tag a /\
          ht_lstore named types nodes ks p cap base tbl masks s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h i j k s /\ read RDI s = p /\
          ht_loutput named types nodes t p cap base tbl masks s)
     (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX;R8;R9;R10;R11;RBX;R12;R13;R14;R15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_add p (word 8))] ,,
      MAYCHANGE [memory :> bytes(word_sub stack (word 64),24);
                 memory :> bytes(masks,4*(cap+1));memory :> bytes(tbl,8*(2 EXP 28));
                 memory :> bytes(base,16*cap)])`;;


let HT_CLOSE_AFTER = prove
 (ht_close_after_spec,
  REWRITE_TAC[SOME_FLAGS;ht_close_regs;ht_close_saved] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_close_place pc (word_sub stack (word 40)) (p:int64) cap base tbl masks 24`
   ASSUME_TAC THENL
   [UNDISCH_TAC `ht_close_place pc stack (p:int64) cap base tbl masks 64` THEN
    REWRITE_TAC[ht_close_place;fst HT_CLOSE_EXEC;ALLPAIRS;ALL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_close_place;fst HT_CLOSE_EXEC;ALLPAIRS;ALL] o
    check (fun th -> is_comb(concl th) && rand(concl th) = `64`)) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_close_mc,HT_CLOSE_EXEC,0,ht_close_mc,HT_CLOSE_JOIN)
   [`pc:num`;`word_sub stack (word 40):int64`;`p:int64`;`cap:num`;`base:int64`;
    `tbl:int64`;`masks:int64`;`named:num->term->bool`;`types:num->type->bool`;
    `nodes:num->ht_local->bool`;`ks:int64 list`;`t:ht_local`;`tag:num`;`a:num`;`b:num`] 1 THEN
  HT_WRAP_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_close_mc,HT_CLOSE_EXEC,0,ht_close_mc,
    REWRITE_RULE[ht_close_saved;ht_close_regs] HT_CLOSE_RETURN)
   [`pc:num`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;`i:int64`;`j:int64`;`k:int64`;
    `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;`named:num->term->bool`;
    `types:num->type->bool`;`nodes:num->ht_local->bool`;`t:ht_local`] 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CLOSE_FAIL = prove
 (`!pc q stack ra rbx0 h i j k. q = 138 \/ q = 176 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word(pc+q) /\
          read RSP s = word_sub stack (word 40) /\ ht_close_saved stack rbx0 h i j k s /\
          read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h i j k s /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RBX;R12;R13;R14;R15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_close_saved;ht_close_regs;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_close_mc,HT_CLOSE_EXEC,0,ht_close_mc,HT_CLOSE_ZERO)
   [`pc:num`;`q:num`] 1 THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_close_mc,HT_CLOSE_EXEC,0,ht_close_mc,REWRITE_RULE[ht_close_saved;ht_close_regs] HT_CLOSE_POP)
   [`pc:num`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;`i:int64`;`j:int64`;`k:int64`] 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;


let ht_close_changes = new_definition
 `ht_close_changes stack p cap base tbl masks size =
    MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX;R8;R9;R10;R11;RBX;R12;R13;R14;R15] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add p (word 8));
               memory :> bytes64 (word_add p (word 64))] ,,
    MAYCHANGE [memory :> bytes(word_sub stack (word size),size);
               memory :> bytes(masks,4*(cap+1));memory :> bytes(tbl,8*(2 EXP 28));
               memory :> bytes(base,16*cap)]`;;

let ht_closing = new_definition
 `ht_closing n <=>
   !pc stack ra rbx0 h ii jj k p cap base tbl masks named types nodes ks i t j v d.
    ht_close_place pc stack p cap base tbl masks (48*n+16) /\
    ht_codes named /\ ht_codes types /\ named j v /\ 0 < j /\ j < 2 EXP 31 /\
    nodes i t /\ d+n < 2 EXP 31
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ ht_close_regs rbx0 h ii jj k s /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [p;word i;word j;word d;word n] s /\
          ht_lstore named types nodes ks p cap base tbl masks s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h ii jj k s /\ read RDI s = p /\
          ht_loutput named types nodes (ht_close v d t) p cap base tbl masks s)
     (ht_close_changes stack p cap base tbl masks (48*n+16))`;;

let ht_takes_child = new_definition
 `ht_takes_child named types nodes t tag a x <=>
    !ns b. (!i u. nodes i u ==> ns i u) /\ ns b x ==>
            ht_lshape named types ns t tag a b`;;

let ht_close_second_spec =
 `!n. ht_closing n ==>
   !pc stack ra rbx0 h ii jj k p cap base tbl masks named types nodes ks i x j v d tag a t r r' r'' r'''.
    ht_close_place pc stack p cap base tbl masks (48*SUC n+16) /\
    ht_codes named /\ ht_codes types /\ named j v /\ 0 < j /\ j < 2 EXP 31 /\
    nodes i x /\ d+n < 2 EXP 31 /\
    (tag = 2 \/ tag = 3) /\ a < 2 EXP 31 /\
    ht_takes_child named types nodes t tag a (ht_close v d x)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word pc /\
          read RSP s = word_sub stack (word 48) /\ ht_close_saved stack rbx0 h ii jj k s /\
          ht_close_regs (ht_close_top tag a) r r' r'' r''' s /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_sub stack (word 48))) s = word(pc+176) /\
          C_ARGUMENTS [p;word i;word j;word d;word n] s /\
          ht_lstore named types nodes ks p cap base tbl masks s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h ii jj k s /\ read RDI s = p /\
          ht_loutput named types nodes t p cap base tbl masks s)
     (ht_close_changes stack p cap base tbl masks (48*SUC n+16))`;;


let ht_close_descend_spec =
 `!pc stack p cap base tbl masks n.
    ht_close_place pc (stack:int64) p cap base tbl masks (48*SUC n+16)
    ==> ht_close_place pc (word_sub stack (word 48)) p cap base tbl masks (48*n+16) /\
        ht_close_place pc stack p cap base tbl masks 64`;;


let HT_CLOSE_DESCEND = prove
 (ht_close_descend_spec,
  REWRITE_TAC[ht_close_place;fst HT_CLOSE_EXEC;ALLPAIRS;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN (ASM_ARITH_TAC ORELSE NONOVERLAPPING_TAC));;

let HT_CLOSE_SECOND = prove
 (ht_close_second_spec,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ht_close_changes;ht_close_regs;ht_close_saved;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_CLOSE_DESCEND) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_close_place;fst HT_CLOSE_EXEC;ALLPAIRS;ALL] o
    check (fun th -> is_comb(concl th) && rand(concl th) = `48*SUC n+16`)) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_close_mc,HT_CLOSE_EXEC,0,ht_close_mc,
    REWRITE_RULE[ht_closing;ht_close_regs;ht_close_changes] (ASSUME `ht_closing n`))
   [`pc:num`;`word_sub stack (word 48):int64`;`word(pc+176):int64`;
    `ht_close_top tag a`;`r:int64`;`r':int64`;`r'':int64`;`r''':int64`;
    `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`i:num`;`x:ht_local`;`j:num`;`v:term`;`d:num`] 1 THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 48)) (word 8):int64 = word_sub s (word 40)`;
    WORD_RULE `word_sub (word_sub s (word 48)) (word(48*n+16)):int64 =
               word_sub s (word(48*SUC n+16))`]) THEN
  UNDISCH_TAC `ht_loutput named types nodes (ht_close v d x) p cap base tbl masks s1` THEN
  REWRITE_TAC[ht_loutput] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `ns:num->ht_local->bool` (X_CHOOSE_THEN `ws:int64 list` STRIP_ASSUME_TAC))) THENL
   [X86_SUBROUTINE_SIM_TAC
     (ht_close_mc,HT_CLOSE_EXEC,0,ht_close_mc,
      REWRITE_RULE[ht_close_regs;ht_close_saved] HT_CLOSE_FAIL)
     [`pc:num`;`176`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;
      `ii:int64`;`jj:int64`;`k:int64`] 2 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?b. read RAX s1 = word b /\ 0 < b /\ b < 2 EXP 31 /\
                      ht_lshape named types ns t tag a b`
    (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `val(read RAX s1)` THEN REWRITE_TAC[WORD_VAL] THEN
    SUBGOAL_THEN `0 < val(read RAX s1) /\ val(read RAX s1) <= LENGTH(ws:int64 list) /\
                  LENGTH ws <= cap` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ht_lstore named types ns ws p cap base tbl masks s1` THEN
      REWRITE_TAC[ht_lstore;ht_dictionary] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC (INST_TYPE [`:ht_local`,`:A`] HT_GRAPH_BOUND) THEN MAP_EVERY EXISTS_TAC
       [`ht_lkey named types`;`ns:num->ht_local->bool`;`ht_close v d x`] THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    UNDISCH_TAC `ht_takes_child named types nodes t tag a (ht_close v d x)` THEN
    REWRITE_TAC[ht_takes_child] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_close_mc,HT_CLOSE_EXEC,0,ht_close_mc,REWRITE_RULE[ht_close_regs;ht_close_saved] HT_CLOSE_AFTER)
   [`pc:num`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;`ii:int64`;`jj:int64`;`k:int64`;
    `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `named:num->term->bool`;`types:num->type->bool`;`ns:num->ht_local->bool`;
    `ws:int64 list`;`t:ht_local`;`tag:num`;`a:num`;`b:num`] 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM ht_loutput] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_LOUTPUT_EXTEND THEN EXISTS_TAC `ns:num->ht_local->bool` THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
     `word_sub s (word 64):int64 =
      word_add (word_sub s (word(48*SUC n+16))) (word(48*n))`]) THEN MONOTONE_MAYCHANGE_TAC]);;
