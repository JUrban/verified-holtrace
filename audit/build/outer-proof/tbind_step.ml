(* One successful pair now contains two type IDs with a variable on the left. *)
needs "../outer-proof/toperand.ml";;

let ht_tb_head_spec =
 `!pc tb slots types tys p n i j q.
    n < 2 EXP 64 - 1 /\ nonoverlapping (word pc,69) (p,16) /\
    ht_slot tys i (SND q) /\ ht_slot tys j (FST q) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tbind_mc /\
          ht_tb_ready tb slots types tys s /\
          read RIP s = word(pc+6) /\
          read RDI s = tb /\ read RSI s = slots /\
          read R10 s = p /\ read R11 s = word(SUC n) /\
          read (memory :> bytes64 p) s = word i /\
          read (memory :> bytes64 (word_add p (word 8))) s = word j)
     (\s. read RIP s = word(pc+66) \/
          read RIP s = word(pc+6) /\ read R10 s = word_add p (word 16) /\ read R11 s = word n /\
          ht_typevar (SND q) /\
          types (val(read (memory :> bytes64 p) s)) (SND q) /\
          types (val(read (memory :> bytes64 (word_add p (word 8))) s)) (FST q))
     (ht_sb_post p 1)`;;

let HT_TB_HEAD_STEP = prove
 (ht_tb_head_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  UNDISCH_THEN `ht_tb_ready tb slots types tys s` (LABEL_TAC "slots" o REWRITE_RULE[ht_tb_ready]) THEN
  let pick i v x k = USE_THEN "slots" (fun th -> FIRST_ASSUM(fun h ->
      (X_CHOOSE_THEN x (X_CHOOSE_THEN k STRIP_ASSUME_TAC)) (MP (SPECL [i;v] th) h))) in
  pick `i:num` `SND(q:type#type)` `x:int64` `key:int64` THEN
  pick `j:num` `FST(q:type#type)` `y:int64` `key':int64` THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`tb:int64`;`slots:int64`;`p:int64`;
    `n:num`;`word i:int64`;`word j:int64`;`x:int64`;`y:int64`;`key:int64`] HT_TB_READ)
    (ASSUME `n < 2 EXP 64 - 1`)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_SB_READ_KEEP)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC;DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SB_RO_POST THEN ASM_REWRITE_TAC[]] THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`p:int64`;`n:num`;`x:int64`;`y:int64`] HT_TB_WRITE)
      (ASSUME `nonoverlapping (word pc:int64,69) (p:int64,16)`)) THENL
   [UNDISCH_TAC `ht_sb_regs s t` THEN REWRITE_TAC[ht_sb_regs] THEN STRIP_TAC THEN
    UNDISCH_TAC `bytes_loaded s (word pc) ht_tbind_mc` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_SB_SKIP THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SB_WRITE_KEEP THEN ASM_REWRITE_TAC[]);;
