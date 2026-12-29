(* The slow branch enters the existing declaration hook. Neither
   fast tag can publish a definition or advance the task cursor. *)
let ht_late_hook_spec =
 `!pc stack ctx k fresh left.
    k < 256 /\ nonoverlapping (word(pc+25720),147) (word_sub stack (word 16),8) ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
          bytes_loaded s (word(pc+191)) ht_late_mc /\
          read RIP s = word(pc+191) /\ read RSP s = word_sub stack (word 8) /\
          read RBX s = ctx /\ read RDX s = word k /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh /\
          read (memory :> bytes64 (word_add ctx (word 504))) s = left)
     (\s. ht_late_at pc k fresh s /\
          read RSP s = ht_td_sp (ht_an_watch (word k) fresh left) stack /\
          (ht_an_watch (word k) fresh left ==>
           read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+25779)))
     (ht_td_hook_frame stack)`;;

let HT_LATE_HOOK_FRAME = prove
 (`!stack. (ht_tg_step ,, ht_td_hook_frame stack) subsumed ht_td_hook_frame stack`,
  REWRITE_TAC[ht_tg_step;ht_td_hook_frame;SOME_FLAGS] THEN GEN_TAC THEN SUBSUMED_MAYCHANGE_TAC);;

let HT_LATE_HOOK = prove
 (ht_late_hook_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_late_at] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM ADD_ASSOC;ARITH] (SPECL
    [`pc+191`;`ctx:int64`;`k:num`;`fresh:int64`] HT_LATE_PROBE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ASM_CASES_TAC `ht_late_hit k fresh` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ht_og_now THEN
    SUBGOAL_THEN `~ht_an_watch (word k) fresh left` ASSUME_TAC THENL
     [UNDISCH_TAC `ht_late_hit k fresh` THEN REWRITE_TAC[ht_late_hit;ht_an_watch] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[ARITH];ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
    ASM_REWRITE_TAC[ht_td_sp] THEN
    MATCH_MP_TAC (REWRITE_RULE[subsumed] (SPEC `stack:int64` HT_TD_HOOK_SKIP)) THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`word k:int64`;`fresh:int64`;`left:int64`] HT_TD_HOOK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN ht_og_now THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[subsumed] (SPEC `stack:int64` HT_LATE_HOOK_FRAME)) THEN
  REWRITE_TAC[seq] THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
