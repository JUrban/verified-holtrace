(* The sign bit separates direct writes from collision-checked probes.
   The two primitive constants jump directly to the write path. *)
needs "../../proof/mask_append.ml";;

let ht_mchoice = new_definition
 `ht_mchoice pc flag (rip:int64) <=>
    rip = word(pc+234) \/ rip = word(pc+238) /\ ~bit 31 (word_zx (flag:int64):int32)`;;

let HT_MCLASSIFY = prove
 (`!pc flag.
    ensures x86
      (\s. bytes_loaded s (word pc) ht_mproject_mc /\
           ht_mchoice pc flag (read RIP s) /\ read RDX s = flag)
      (\s. read RIP s = (if bit 31 (word_zx flag:int32) then word(pc+285) else word(pc+238)))
      (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS;ht_mchoice] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [X86_STEPS_TAC HT_MPROJECT_EXEC [1;2];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[GSYM MSB_IVAL;DIMINDEX_32;ARITH]);;

let HT_MCALL = prove
 (`!pc stack. nonoverlapping (word_sub stack (word 8),8) (word pc,LENGTH ht_mproject_mc)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mproject_mc /\ read RIP s = word(pc+285) /\
          read RSP s = stack)
     (\s. read RIP s = word(pc+583) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+290))
     (MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))])`,
  REWRITE_TAC[fst HT_MPROJECT_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MPROJECT_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_memit_spec =
 `!pc stack p cap base tbl masks named types nodes ks used k t flag.
    ht_codes named /\ ht_codes types /\ ht_plain_prefix named nodes used /\
    named (SUC used) t /\ ht_lkey named types nodes k (ht_localize t []) /\
    word_zx (flag:int64) = ht_proj_mask (ht_named_id named) (ht_localize t []) /\
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(p,40);(masks,4*(cap+1))]
                           [(base,16*cap);(tbl,8*(2 EXP 24))] /\
    nonoverlapping (p,40) (masks,4*(cap+1)) /\
    nonoverlapping (word pc,LENGTH ht_mproject_mc) (word_sub stack (word 24),24) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_mproject_mc);(word_sub stack (word 24),24)]
                 [(p,40);(masks,4*(cap+1));(base,16*cap);(tbl,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_mproject_mc /\ ht_mchoice pc flag (read RIP s) /\
           read RSP s = stack /\ read RDI s = p /\ read RSI s = k /\ read RDX s = flag /\
           ht_mstore named types nodes ks p cap base tbl masks s)
      (\s. read RIP s = word(pc + (if read RAX s = word 0 then 326 else 295)) /\
           read RSP s = stack /\ read RDI s = p /\
           ht_moutput named types nodes (ht_localize t []) p cap base tbl masks s)
      (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add p (word 8))] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 24),24);
                  memory :> bytes(masks,4*(cap+1));
                  memory :> bytes(tbl,8*(2 EXP 24));memory :> bytes(base,16*cap)])`;;

let HT_MEMIT = prove
 (ht_memit_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_MPROJECT_EXEC;SOME_FLAGS;
              ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_MCLASSIFY)
   [`pc:num`;`flag:int64`] 1 THEN
  ASM_CASES_TAC `bit 31 (ht_proj_mask (ht_named_id named) (ht_localize t []))` THEN
  FIRST_X_ASSUM (fun th ->
    let eq = ASSUME `word_zx (flag:int64) = ht_proj_mask (ht_named_id named) (ht_localize t [])` in
    RULE_ASSUM_TAC (REWRITE_RULE[th;eq]) THEN ASSUME_TAC th THEN ASSUME_TAC eq) THENL
   [ALL_TAC;
    X86_SUBROUTINE_SIM_TAC
     (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,
      REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads] HT_MAPPEND)
     [`pc:num`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
      `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
      `ks:int64 list`;`used:num`;`k:int64`;`t:term`;`flag:int64`] 2 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_MCALL)
   [`pc:num`;`stack:int64`] 2 THEN
  SUBGOAL_THEN `~ht_direct_key named (ht_localize t [])` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HT_DIRECT_BRANCH];ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,583,ht_lintern_mc,
    REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads] HT_MINTERN)
   [`named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `ht_localize t []`;`k:int64`;`flag:int64`;
    `pc+583`;`word_sub stack (word 8):int64`;`word(pc+290):int64`] 3 THEN
  HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN `?r:int64. read RAX s3 = r` (X_CHOOSE_TAC `r:int64`) THENL
   [MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?m:(int64->byte). read memory s3 = m`
   (X_CHOOSE_TAC `m:int64->byte`) THENL [MESON_TAC[];ALL_TAC] THEN
  let unfold = [ht_moutput;ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads;
                READ_COMPONENT_COMPOSE] in
  let output = REWRITE_RULE (ASSUME `read RAX s3 = r`::
       ASSUME `read memory s3 = (m:int64->byte)`::unfold)
    (ASSUME `ht_moutput named types nodes (ht_localize t []) p cap base tbl masks s3`) in
  X86_STEPS_TAC HT_MPROJECT_EXEC [4;5] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[VAL_EQ_0] THEN CONJ_TAC THENL
   [CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC (ASSUME `read RAX s5 = r`::ASSUME `read memory s5 = (m:int64->byte)`::unfold)
    THEN ACCEPT_TAC output;
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_sub s (word 8):int64 =
      word_add (word_sub s (word 24)) (word 16)`]) THEN MONOTONE_MAYCHANGE_TAC]);;

let HT_MCHOICE_INIT = prove
 (`(!pc flag. ht_mchoice pc flag (word(pc+234))) /\
   (!pc. ht_mchoice pc (word 0) (word(pc+238)))`,
  REWRITE_TAC[ht_mchoice;WORD_ZX_0;BIT_WORD_0]);;

let HT_MOUTPUT_SAME = prove
 (`!nodes:num->ht_local->bool. !j u. nodes j u /\ ht_plain_local u ==> ?i. nodes i u`,
  MESON_TAC[]);;
