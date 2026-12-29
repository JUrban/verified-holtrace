(* The two comparisons on a binding suffice to establish Model's INST
   side condition. The cache supplies both exact projected terms. *)
needs "../outer-proof/sbind_frame.ml";;

let ht_sb_selected = new_definition
 `ht_sb_selected named nodes q x u v <=>
    ht_replacement (SND q) (FST q) /\ ht_named_id named (SND q) = val(word_ushr x 32) /\
    nodes (val(word_zx (u:int32):int64)) (HLeaf(HFree(SND q))) /\
    nodes (val(word_zx (v:int32):int64)) (ht_localize (FST q) [])`;;

let ht_sb_choose_spec =
 `!wire slots cache named types nodes tms s i j q.
    ht_sb_ready wire slots cache named types nodes tms s /\
    ht_slot tms i (SND q) /\ ht_slot tms j (FST q) ==>
    ?x y key u v.
      read (memory :> bytes64 (ht_cell slots (val(word i:int64)))) s = x /\
      read (memory :> bytes64 (ht_cell slots (val(word j:int64)))) s = y /\
      read (memory :> bytes64 (ht_key_addr wire (word_ushr x 32))) s = key /\
      read (memory :> bytes32 (word_add cache (word(4 * val(word_ushr x 32))))) s = u /\
      read (memory :> bytes32 (word_add cache (word(4 * val(word_ushr y 32))))) s = v /\
      ((word_zx y:int32) = word_zx x /\ word_ushr key 62 = word 0 ==>
         ht_sb_selected named nodes q x u v)`;;

let HT_SB_CHOOSE = prove
 (ht_sb_choose_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sb_ready] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "slots"))) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `i < 2 EXP 64 /\ j < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_slot;LT_TRANS];ALL_TAC] THEN
  let pick i t x k u =
    USE_THEN "slots" (fun th -> FIRST_ASSUM(fun h ->
      (X_CHOOSE_THEN x (X_CHOOSE_THEN k (X_CHOOSE_THEN u STRIP_ASSUME_TAC)))
        (MP (SPECL [i;t] th) h))) in
  pick `i:num` `SND(q:term#term)` `x:int64` `key:int64` `u:int32` THEN
  pick `j:num` `FST(q:term#term)` `y:int64` `key':int64` `v:int32` THEN
  MAP_EVERY EXISTS_TAC [`x:int64`;`y:int64`;`key:int64`;`u:int32`;`v:int32`] THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `typeof(FST q) = typeof(SND q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_codes];ALL_TAC] THEN
  SUBGOAL_THEN `?a ty. SND(q:term#term) = Var a ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_THEN `SND(q:term#term) = Var a ty` (fun th ->
    RULE_ASSUM_TAC (REWRITE_RULE[th;ht_localize;ht_find_ref;typeof]) THEN
    ASM_REWRITE_TAC[ht_sb_selected;th;ht_replacement]));;

let ht_sb_head_spec =
 `!pc wire slots cache named types nodes tms p n mask i j q.
    n < 2 EXP 64 - 1 /\ nonoverlapping (word pc,96) (p,16) /\
    ht_slot tms i (SND q) /\ ht_slot tms j (FST q) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sbind_mc /\
          ht_sb_ready wire slots cache named types nodes tms s /\
          read RIP s = word(pc+9) /\ read R8 s = word_zx (mask:int32) /\
          read RDI s = wire /\ read RSI s = slots /\ read R9 s = cache /\
          read R10 s = p /\ read R11 s = word(SUC n) /\
          read (memory :> bytes64 p) s = word i /\
          read (memory :> bytes64 (word_add p (word 8))) s = word j)
     (\s. read RIP s = word(pc+93) \/
          read RIP s = word(pc+9) /\ read R10 s = word_add p (word 16) /\ read R11 s = word n /\
          read R8 s = word_zx (word_or mask (ht_ref_mask (ht_named_id named) (HFree(SND q)))) /\
          ht_replacement (SND q) (FST q) /\
          nodes (val(read (memory :> bytes64 p) s)) (HLeaf(HFree(SND q))) /\
          nodes (val(read (memory :> bytes64 (word_add p (word 8))) s)) (ht_localize (FST q) []))
     (ht_sb_post p 1)`;;

let HT_SB_HEAD_STEP = prove
 (ht_sb_head_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_SB_CHOOSE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`wire:int64`;`slots:int64`;`cache:int64`;`p:int64`;
    `n:num`;`word i:int64`;`word j:int64`;`x:int64`;`y:int64`;`key:int64`] HT_SB_READ)
    (ASSUME `n < 2 EXP 64 - 1`)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_SB_READ_KEEP)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC;DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SB_RO_POST THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ht_sb_selected named nodes q (x:int64) u v` MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_sb_selected] THEN STRIP_TAC] THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`cache:int64`;`p:int64`;`n:num`;
      `word_ushr x 32:int64`;`word_ushr y 32:int64`;`u:int32`;`v:int32`;`mask:int32`] HT_SB_WRITE)
      (ASSUME `nonoverlapping (word pc:int64,96) (p:int64,16)`)) THENL
   [UNDISCH_TAC `ht_sb_regs s t` THEN REWRITE_TAC[ht_sb_regs] THEN STRIP_TAC THEN
    UNDISCH_TAC `bytes_loaded s (word pc) ht_sbind_mc` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ref_mask] THEN MATCH_MP_TAC HT_SB_SKIP THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SB_WRITE_KEEP THEN ASM_REWRITE_TAC[]);;
