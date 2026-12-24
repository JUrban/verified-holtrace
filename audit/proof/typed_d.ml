(* D from the typed gate entry, including rejection while another rule
   or type introduction is pending. *)
needs "../../proof/typed_jump.ml";;

let ht_tg_d_room = new_definition
 `ht_tg_d_room pc (stack:int64) ctx a bs tbl <=>
   ALL (\r. nonoverlapping r (word_add ctx (word 400),8))
      [(stack,8);(a,LENGTH(bs:byte list));(tbl,512);(word pc,6957)] /\
   ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc,6957);(a,LENGTH bs);(tbl,512);(ctx,512)] /\
   ALL (nonoverlapping (word_add ctx (word 392),8)) [(word pc,6957);(stack,8)]`;;

let HT_TG_D_SPACE = prove
 (`!pc stack ctx a bs tbl. ht_tg_d_room pc stack ctx a bs tbl ==>
    nonoverlapping (word pc,350) (word_add ctx (word 400),8) /\
    ALL (\r. nonoverlapping r (word_add ctx (word 400),8)) [(stack,8);(a,LENGTH bs);(tbl,512)] /\
    nonoverlapping (word(pc+5488),339) (word_add ctx (word 400),8) /\
    ALL (nonoverlapping (word_sub stack (word 8),8))
        [(word(pc+5488),339);(a,LENGTH bs);(tbl,512)] /\
    ALL (nonoverlapping (word_add ctx (word 392),8)) [(word(pc+5488),339);(stack,8)]`,
  REWRITE_TAC[ht_tg_d_room;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let ht_tg_d_effect = new_definition
 `ht_tg_d_effect stack ctx s t <=>
    ht_claim_regs s t /\
    ht_protected [(word_sub stack (word 8),8);(word_add ctx (word 392),8);
                  (word_add ctx (word 400),8)] s t`;;

let HT_TG_D_EFFECT = prove
 (`!stack ctx s t u v.
    ht_tg_step s t /\ ht_tg_log ctx t u /\ ht_dr_changes ctx stack u v ==>
    ht_tg_d_effect stack ctx s v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_TG_STEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_LOG_KEEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_D_KEEP) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs;ht_protected;ALL;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_tg_d_effect;ht_claim_regs;ht_protected;ALL;READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `read (bytes(a,n)) (read memory u)` THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[]);;

let HT_TG_D_REJECT = prove
 (`!stack ctx s t u. ht_tg_step s t /\ ht_sm_return_frame t u ==>
    ht_tg_d_effect stack ctx s u`,
  SUBGOAL_THEN `!s t. ht_sm_return_frame s t ==> ht_claim_regs s t /\ read memory t = read memory s`
    ASSUME_TAC THENL [REWRITE_TAC[ht_sm_return_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC;ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_TG_STEP) THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`t:x86state`;`u:x86state`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs]) THEN
  ASM_REWRITE_TAC[ht_tg_d_effect;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE]);;

let HT_TG_CODE_LOG = prove
 (`!ctx pc code s t.
    ht_tg_log ctx s t /\ nonoverlapping (pc,LENGTH code) (word_add ctx (word 400),8) /\
    bytes_loaded s pc code ==> bytes_loaded t pc code`,
  REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_LOG_KEEP) THEN
  MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC
    [`[(word_add ctx (word 400):int64,8)]`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL]);;

let HT_TG_D_STAGE = prove
 (`!pc stack ra ctx tbl a bs s t u n.
    ht_tg_d_room pc stack ctx a bs tbl /\ bytes_loaded s (word pc) ht_typedgate_mc /\
    ht_tg_decode stack ra ctx tbl a bs s /\
    read (memory :> bytes64 (word_add ctx (word 464))) s = n /\
    ht_tg_step s t /\ ht_tg_log ctx t u ==>
    bytes_loaded u (word(pc+5488)) ht_dread_mc /\
    ht_tg_decode stack ra ctx tbl a bs u /\
    read (memory :> bytes64 (word_add ctx (word 464))) u = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_D_SPACE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_TG_STEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_LOG_KEEP) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_D) THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TG_CODE_LOG THEN MAP_EVERY EXISTS_TAC [`ctx:int64`;`t:x86state`] THEN
    ASM_REWRITE_TAC[fst HT_DREAD_EXEC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
    MATCH_MP_TAC HT_TG_DECODE_LOG THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_TG_DECODE_STEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `read (memory :> bytes64 (word_add ctx (word 464))) t` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HT_TG_WORD_SAVED THEN EXISTS_TAC `word_add ctx (word 400):int64` THEN
      ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]]]);;

let HT_TG_D_TAG = prove
 (`!pc stack ctx a bs tbl t u.
    ht_tg_d_room pc stack ctx a bs tbl /\ ht_dr_changes ctx stack t u ==>
    read (memory :> bytes64 (word_add ctx (word 400))) u =
    read (memory :> bytes64 (word_add ctx (word 400))) t`,
  REWRITE_TAC[ht_tg_d_room;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT2 o MATCH_MP HT_TG_D_KEEP) THEN
  MP_TAC(ISPECL [`[(word_sub stack (word 8):int64,8);(word_add ctx (word 392),8)]`;
    `t:x86state`;`u:x86state`;`word_add ctx (word 400):int64`;`8`] HT_PROTECTED_WORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[WORD_ADD_0;ARITH]);;

let HT_TG_D_START = prove
 (`!ctx ds req s tag.
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\
    ht_tg_status ctx ds req s /\ tag = word 68 ==>
    ht_tg_route tag (read (memory :> bytes64 (word_add ctx (word 392))) s)
                    (read (memory :> bytes64 (word_add ctx (word 152))) s) =
         (if ht_full_replaceable req then 74 else 61)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_TG_STATUS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_SIMP_TAC[HT_TG_D_OR_FAIL]);;

let ht_tg_d_spec =
 `!pc stack ra ctx tbl a bs policy ds tys tms db labels req.
    ht_tg_d_room pc stack ctx a bs tbl /\ LENGTH bs < 2 EXP 64 - 1 /\
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_typedgate_mc /\ read RIP s = word pc /\
          read RDX s = word 68 /\ ht_tg_decode stack ra ctx tbl a bs s /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word(LENGTH(ht_operators ds)) /\
          ht_tg_status ctx ds req s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
           read (memory :> bytes64 (word_add ctx (word 400))) s = word 68 /\
           ?next. ht_full_record policy (CONS 68 (MAP val bs)) (ds,tys,tms,db,labels,req) =
                   SOME(ds,tys,tms,db,labels,next) /\ ht_dr_pending ctx ds next s))
     (ht_tg_d_effect stack ctx)`;;

let ht_tg_route_call tag =
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;tag;
     `read (memory :> bytes64 (word_add ctx (word 392))) s`;
     `read (memory :> bytes64 (word_add ctx (word 152))) s`] HT_TG_ROUTE);;

let HT_TG_D_MACHINE = prove
 (ht_tg_d_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_D_SPACE) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_CODE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_decode]) THEN
  MP_TAC(INST [`word 68:int64`,`tag:int64`] (SPEC_ALL HT_TG_D_START)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  ht_tg_route_call `word 68:int64` THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
  ASM_CASES_TAC `ht_full_replaceable req` THEN
  FIRST_X_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THENL
   [MP_TAC(SPECL [`pc:num`;`ctx:int64`;`word 68:int64`;`F`] HT_TG_LOG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(HT_CHAIN_TAC o REWRITE_RULE[])] THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC];
    HT_CHAIN_TAC(SPEC_ALL HT_TG_RETURN) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TG_D_REJECT THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`word(LENGTH(ht_operators ds)):int64`,`n:int64`] (SPEC_ALL HT_TG_D_STAGE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tg_decode])] THEN
  MP_TAC(INST [`pc+5488`,`pc:num`] (SPEC_ALL HT_DREAD_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) ASSUME_TAC) THEN
  MP_TAC(INST [`u:x86state`,`t:x86state`;`v:x86state`,`u:x86state`] (SPEC_ALL HT_TG_D_TAG)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TG_D_EFFECT THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN ASM_REWRITE_TAC[]);;
