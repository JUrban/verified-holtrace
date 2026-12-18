(* The shared dispatcher preserves the full pending-type code on
   declaration and name records. The typed gate rejects an attempt
   to replace a pending subset claim with a different inference. *)
needs "../../proof/typed_law.ml";;
needs "../../proof/outer_opcode.ml";;

let ht_td_forward = new_definition
 `ht_td_forward k fresh <=>
    k = 47 \/ 97 <= k \/ val(fresh:int64) <= 1`;;

let ht_td_flag = new_definition
 `ht_td_flag k fresh = if k = 67 \/ k = 47 \/ 97 <= k then fresh else word 0:int64`;;

let HT_TD_FORWARD_ROUTE = prove
 (`!k fresh wait. k < 256 /\ ~(k = 98) /\ ~(k = 99) /\ ~(k = 65) /\ ~(k = 68) /\
    (k = 116 ==> val fresh <= 1) ==>
    ht_tg_route (word k) fresh wait = (if ht_td_forward k fresh then 56 else 61)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word k:int64) = k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_tg_route;ht_td_forward] THEN
  ASM_REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH;GSYM NOT_LE] THEN
  ASM_CASES_TAC `k = 116` THENL [ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC);;

let ht_td_forward_frame = new_definition
 `ht_td_forward_frame ctx s t <=>
    ht_claim_regs s t /\ read RCX t = read RCX s /\ read RDX t = read RDX s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\
    ht_protected (ht_outer_changes ctx) s t`;;

let HT_TD_FORWARD_FRAME = prove
 (`!ctx s t u. ht_tg_step s t /\ ht_td_forward_frame ctx t u ==>
    ht_td_forward_frame ctx s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_td_forward_frame]) THEN
  ASM_REWRITE_TAC[ht_td_forward_frame;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE]);;

let HT_TD_FORWARD_BAD = prove
 (`!ctx s t. ht_sm_return_frame s t ==> ht_td_forward_frame ctx s t`,
  SUBGOAL_THEN `!s t. ht_sm_return_frame s t ==> read memory t = read memory s` ASSUME_TAC THENL
   [REWRITE_TAC[ht_sm_return_frame] THEN HT_READ_FRAME_TAC;ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (ASSUME_TAC o MATCH_MP h)) THEN
  ASM_REWRITE_TAC[ht_td_forward_frame;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  UNDISCH_TAC `ht_sm_return_frame s t` THEN REWRITE_TAC[ht_sm_return_frame] THEN HT_READ_FRAME_TAC);;

let ht_td_forward_spec =
 `!pc stack ra ctx k fresh.
    ~(k = 0) /\ k < 256 /\ ~(k = 98) /\ ~(k = 99) /\ ~(k = 65) /\ ~(k = 68) /\
    (k = 116 ==> val fresh <= 1) /\
    ALL (nonoverlapping (word(pc+15185),3578)) (ht_outer_changes ctx) ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+18763)) ht_typedgate_mc /\
          bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
          read RIP s = word(pc+18763) /\ read RSP s = stack /\ read RBX s = ctx /\ read RDX s = word k /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh)
     (\s. if ht_td_forward k fresh then
            read RIP s = ht_outer_select (pc+15185) k (~(fresh = word 0)) /\ read RSP s = stack /\
            read (memory :> bytes64 (word_add ctx (word 400))) s = word k /\
            read (memory :> bytes64 (word_add ctx (word 392))) s = ht_td_flag k fresh
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (ht_td_forward_frame ctx)`;;

let HT_TD_FORWARD = prove
 (ht_td_forward_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_CODE) THEN
  let wait = `read (memory :> bytes64 (word_add ctx (word 152))) s` in
  MP_TAC(SPECL [`k:num`;`fresh:int64`;wait] HT_TD_FORWARD_ROUTE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc+18763`;`ctx:int64`;`word k:int64`;`fresh:int64`;wait] HT_TG_ROUTE) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
  ASM_CASES_TAC `ht_td_forward k fresh` THEN
  FIRST_X_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THENL
   [HT_CHAIN_TAC(REWRITE_RULE[GSYM ADD_ASSOC;ARITH] (SPEC `pc+15185` HT_TG_PREVIOUS)) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE;GSYM ADD_ASSOC;ARITH]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC];
    HT_CHAIN_TAC(SPECL [`pc+18763`;`stack:int64`;`ra:int64`] HT_TG_RETURN) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_FORWARD_FRAME THEN EXISTS_TAC `t:x86state` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_FORWARD_BAD THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP o
    check (vfree_in `v:x86state` o concl)) THEN
  MP_TAC(SPECL [`pc+15185`;`ctx:int64`;`k:num`;`fresh:int64`] HT_RAW_SELECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_WRITES) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_td_flag] THEN
  MATCH_MP_TAC HT_TD_FORWARD_FRAME THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TD_FORWARD_FRAME THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[ht_td_forward_frame]);;
