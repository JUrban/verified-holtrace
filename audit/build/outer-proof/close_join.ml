(* Finish a compound close after the last recursive call succeeds. *)
needs "../outer-proof/close_repack.ml";;

let HT_LMASK_READ = prove
 (`!named types nodes ks masks i t s.
    ht_graph (ht_lkey named types) nodes ks /\
    ht_lmasks named nodes (LENGTH ks) masks s /\ nodes i t
    ==> read (memory :> bytes32 (word_add masks (word(4*i)))) s =
        ht_free_mask (ht_named_id named) t`,
  REWRITE_TAC[ht_lmasks] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i <= LENGTH(ks:int64 list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND];ALL_TAC] THEN ASM_SIMP_TAC[]);;

let ht_close_masks_spec =
 `!named types nodes ks masks tag a b t s.
    ht_graph (ht_lkey named types) nodes ks /\
    ht_lmasks named nodes (LENGTH ks) masks s /\ (tag = 2 \/ tag = 3) /\
    ht_lshape named types nodes t tag a b
    ==> ?l r. read (memory :> bytes32 (word_add masks (word(4*b)))) s = r /\
          (tag = 2 ==> read (memory :> bytes32 (word_add masks (word(4*a)))) s = l) /\
          (if tag = 2 then word_or r l else r) = ht_free_mask (ht_named_id named) t`;;


let HT_CLOSE_MASKS = prove
 (ht_close_masks_spec,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:ht_local` (cases "ht_local")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC) MP_TAC))) THEN
  ASM_REWRITE_TAC[ht_lshape;ht_free_mask;ARITH] THEN STRIP_TAC THEN
  ASM_MESON_TAC[HT_LMASK_READ;WORD_OR_SYM]);;

let ht_close_place = new_definition
 `ht_close_place pc stack p cap base tbl masks size <=>
    cap < 2 EXP 31 /\ size <= 4194304 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(p,72);(masks,4*(cap+1))]
                            [(base,16*cap);(tbl,8*(2 EXP 28))] /\
    nonoverlapping (p,72) (masks,4*(cap+1)) /\
    nonoverlapping (word pc,LENGTH ht_close_mc) (word_sub stack (word size),size) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_close_mc);(word_sub stack (word size),size+8)]
                 [(p,72);(masks,4*(cap+1));(base,16*cap);(tbl,8*(2 EXP 28))]`;;

let ht_close_join_spec =
 `!pc stack p cap base tbl masks named types nodes ks t tag a b.
    ht_close_place pc stack p cap base tbl masks 24 /\
    ht_codes named /\ ht_codes types /\
    (tag = 2 \/ tag = 3) /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\ 0 < b /\
    ht_lshape named types nodes t tag a b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\
          read RIP s = word(pc+176) /\ read RSP s = stack /\ read RDI s = p /\
          read RAX s = word b /\ read RBX s = ht_close_top tag a /\
          ht_lstore named types nodes ks p cap base tbl masks s)
     (\s. read RIP s = word(pc+215) /\ read RSP s = stack /\ read RDI s = p /\
          ht_loutput named types nodes t p cap base tbl masks s)
     (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX;R8;R9;R10;R11;RBX] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_add p (word 8))] ,,
      MAYCHANGE [memory :> bytes(word_sub stack (word 24),24);
                 memory :> bytes(masks,4*(cap+1));memory :> bytes(tbl,8*(2 EXP 28));
                 memory :> bytes(base,16*cap)])`;;


let HT_CLOSE_JOIN = prove
 (ht_close_join_spec,
  REWRITE_TAC[ht_close_place;fst HT_CLOSE_EXEC;ALLPAIRS;ALL;SOME_FLAGS;ht_lstore] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_lkey named types nodes (ht_pack tag a b) t` ASSUME_TAC THENL
   [REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`tag:num`;`a:num`;`b:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`masks:int64`;`tag:num`;
      `a:num`;`b:num`;`t:ht_local`;`s0:x86state`] HT_CLOSE_MASKS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int32` (X_CHOOSE_THEN `r:int32` STRIP_ASSUME_TAC)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_dictionary;ht_lmasks;HT_STORAGE;ht_heads]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_close_mc,HT_CLOSE_EXEC,0,ht_close_mc,HT_CLOSE_REPACK)
   [`pc:num`;`stack:int64`;`p:int64`;`masks:int64`;`tag:num`;
    `a:num`;`b:num`;`l:int32`;`r:int32`] 1 THEN
  ASSUME_TAC(WORD_BLAST
    `word_zx (word_zx (ht_free_mask (ht_named_id named) t):int64):int32 =
     ht_free_mask (ht_named_id named) t`) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_close_mc,HT_CLOSE_EXEC,225,ht_lintern_mc,
    REWRITE_RULE[ht_lstore;ht_dictionary;ht_lmasks;HT_STORAGE;ht_heads] HT_LINTERN)
   [`named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `t:ht_local`;`ht_pack tag a b`;
    `word_zx (ht_free_mask (ht_named_id named) t):int64`;
    `pc+225`;`word_sub stack (word 8):int64`;`word(pc+215):int64`] 2 THEN
  HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ht_wrap_frame_tac 24);;
