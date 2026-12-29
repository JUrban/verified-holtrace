(* Finish a compound close after the last recursive call succeeds. *)
needs "../outer-proof/mask_repack.ml";;

let HT_MMASK_READ = prove
 (`!named types nodes ks masks i t s.
    ht_graph (ht_lkey named types) nodes ks /\
    ht_mmasks named nodes (LENGTH ks) masks s /\ nodes i t
    ==> read (memory :> bytes32 (word_add masks (word(4*i)))) s =
        ht_proj_mask (ht_named_id named) t`,
  REWRITE_TAC[ht_mmasks] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i <= LENGTH(ks:int64 list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND];ALL_TAC] THEN ASM_SIMP_TAC[]);;

let ht_mclose_masks_spec =
 `!named types nodes ks masks tag a b t s.
    ht_graph (ht_lkey named types) nodes ks /\
    ht_mmasks named nodes (LENGTH ks) masks s /\ (tag = 2 \/ tag = 3) /\
    ht_lshape named types nodes t tag a b
    ==> ?l r. read (memory :> bytes32 (word_add masks (word(4*b)))) s = r /\
          (tag = 2 ==> read (memory :> bytes32 (word_add masks (word(4*a)))) s = l) /\
          (if tag = 2 then word_or r l else word_or r (word(2 EXP 15))) = ht_proj_mask (ht_named_id named) t`;;


let HT_MCLOSE_MASKS = prove
 (ht_mclose_masks_spec,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:ht_local` (cases "ht_local")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC) MP_TAC))) THEN
  ASM_REWRITE_TAC[ht_lshape;ht_proj_mask;ARITH] THEN STRIP_TAC THEN
  ASM_MESON_TAC[HT_MMASK_READ;WORD_OR_SYM]);;

let ht_mclose_place = new_definition
 `ht_mclose_place pc stack p cap base tbl masks size <=>
    cap < 2 EXP 31 /\ size <= 4194304 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(p,72);(masks,4*(cap+1))]
                            [(base,16*cap);(tbl,8*(2 EXP 28))] /\
    nonoverlapping (p,72) (masks,4*(cap+1)) /\
    nonoverlapping (word pc,LENGTH ht_mclose_mc) (word_sub stack (word size),size) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_mclose_mc);(word_sub stack (word size),size+8)]
                 [(p,72);(masks,4*(cap+1));(base,16*cap);(tbl,8*(2 EXP 28))]`;;

let ht_mclose_join_spec =
 `!pc stack p cap base tbl masks named types nodes ks t tag a b save key.
    ht_mclose_place pc stack p cap base tbl masks 24 /\
    ht_codes named /\ ht_codes types /\
    (tag = 2 \/ tag = 3) /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\ 0 < b /\
    ht_lshape named types nodes t tag a b /\ ht_morigin named types nodes t save key
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\
          read RIP s = word(pc+182) /\ read RSP s = stack /\ read RDI s = p /\
          read R12 s = save /\ read R15 s = key /\
          read RAX s = word b /\ read RBX s = ht_close_top tag a /\
          ht_mstore named types nodes ks p cap base tbl masks s)
     (\s. read RIP s = word(pc+241) /\ read RSP s = stack /\ read RDI s = p /\
          ht_moutput named types nodes t p cap base tbl masks s)
     (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX;R8;R9;R10;R11;RBX] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_add p (word 8))] ,,
      MAYCHANGE [memory :> bytes(word_sub stack (word 24),24);
                 memory :> bytes(masks,4*(cap+1));memory :> bytes(tbl,8*(2 EXP 28));
                 memory :> bytes(base,16*cap)])`;;


let HT_MCLOSE_JOIN = prove
 (ht_mclose_join_spec,
  REWRITE_TAC[ht_mclose_place;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL;SOME_FLAGS;ht_mstore] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_lkey named types nodes (ht_pack tag a b) t` ASSUME_TAC THENL
   [REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`tag:num`;`a:num`;`b:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`masks:int64`;`tag:num`;
      `a:num`;`b:num`;`t:ht_local`;`s0:x86state`] HT_MCLOSE_MASKS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int32` (X_CHOOSE_THEN `r:int32` STRIP_ASSUME_TAC)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,HT_MCLOSE_REPACK)
   [`pc:num`;`p:int64`;`masks:int64`;`tag:num`;
    `a:num`;`b:num`;`l:int32`;`r:int32`] 1 THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,HT_MCLOSE_REUSE)
   [`pc:num`;`ht_pack tag a b`;`key:int64`;`save:int64`] 2 THEN
  SUBGOAL_THEN `ht_codes (nodes:num->ht_local->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ht_graph]);ALL_TAC] THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`t:ht_local`;`save:int64`;`key:int64`;`ht_pack tag a b`]
      HT_MORIGIN_COMPARE) THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `ht_pack tag a b = key` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
                           ASSUME_TAC th) THEN DISCH_TAC THENL
   [REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_moutput] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`] THEN
    ASM_REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads] THEN MESON_TAC[];
    ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,HT_MCLOSE_CALL)
   [`pc:num`;`stack:int64`] 3 THEN
  ASSUME_TAC(WORD_BLAST
    `word_zx (word_zx (ht_proj_mask (ht_named_id named) t):int64):int32 =
     ht_proj_mask (ht_named_id named) t`) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,251,ht_lintern_mc,
    REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads] HT_MINTERN)
   [`named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `t:ht_local`;`ht_pack tag a b`;
    `word_zx (ht_proj_mask (ht_named_id named) t):int64`;
    `pc+251`;`word_sub stack (word 8):int64`;`word(pc+241):int64`] 4 THEN
  HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ht_wrap_frame_tac 24);;
