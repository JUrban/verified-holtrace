(* The payload theorem includes the actual writes of a new operator,
   its companion and all three type IDs. Surviving proof cells are
   preserved regardless of the result. *)
needs "../../proof/typed_a_live.ml";;

let ht_tg_a_site = new_definition
 `ht_tg_a_site (region:A->int64#num) names live scratch pc stack a bs tbl ctx layout
    cells ends room limit policy ds tys tms db pin pins rs p q cap <=>
    ht_tg_a_clear pc stack ctx layout a bs tbl cells ends room limit rs pin pins p q /\
    ht_al_site region names live scratch (pc+2589) (ht_tg_sp T stack) a bs tbl ctx layout
      cells ends room limit policy ds tys tms db (ht_tg_buf T stack) (ht_tg_arr stack) 16 pin pins rs p q cap`;;

let ht_tg_a_post = new_definition
 `ht_tg_a_post stack ra ctx layout policy ds tys tms db labels req prior old rs
    p q pin pins mark cap a bs cells ends room limit s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ read (memory :> bytes64 (word_add ctx (word 400))) s = word 65 /\
     ht_al_success ctx layout policy ds tys tms db labels req prior old rs p q pin pins mark cap a bs s) /\
    ht_proof_store (FST layout) cells ends room limit tms db s`;;

let ht_tg_a_call_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout
      cells ends room limit policy ds tys tms db prior old pin pins rs p q mark cap labels req.
    ht_theory policy ds /\ ht_full_replaceable req /\ ht_indexed ds /\
    ht_names_ready ds (MAP SND (MAP FST pins)) /\
    ht_tg_a_site region names live scratch pc stack a bs tbl ctx layout
       cells ends room limit policy ds tys tms db pin pins rs p q cap ==>
    ensures x86
     (\s. read RIP s = word(pc+162) /\
          ht_tg_a_pre pc stack ra a bs tbl ctx layout cells ends room limit ds tys tms db
            prior old rs p q pin pins mark cap s)
     (ht_tg_a_post stack ra ctx layout policy ds tys tms db labels req prior old rs
        p q pin pins mark cap a bs cells ends room limit)
     (ht_tg_sub_effect T stack ctx (ht_tg_a_writes layout stack p q))`;;

let ht_tg_a_args =
 [`ht_tg_buf T stack`,`buf:int64`;`ht_tg_arr stack`,`arr:int64`;`16`,`k:num`;
  `pc+2589`,`pc:num`;`ht_tg_sp T stack`,`stack:int64`;`word(pc+201):int64`,`ra:int64`];;

let HT_TG_A_CALL = prove
 (ht_tg_a_call_spec,
  REWRITE_TAC[ensures;ht_tg_a_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_a_clear]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_a_pre]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_CODE) THEN
  let args = [`T`,`intro:bool`;`word 65:int64`,`tag:int64`;
    `read R12 s`,`x:int64`;`read R13 s`,`y:int64`] in
  MP_TAC(INST args (SPEC_ALL HT_TG_OPEN_CALL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[ht_tg_launch];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST ht_tg_a_args (SPEC_ALL HT_AINSTALL_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [MATCH_MP_TAC HT_TG_A_STAGE THEN MAP_EVERY EXISTS_TAC
      [`ra:int64`;`read R12 s`;`read R13 s`;`s:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h))
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_al_frame])) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_called]) THEN
  HT_CHAIN_TAC(INST args (SPEC_ALL HT_TG_RETURN_CALL)) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TG_SAVED THEN
    MAP_EVERY EXISTS_TAC [`ht_tg_a_writes layout stack p q`;`t:x86state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[ht_tg_a_writes];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_CLOSE_KEEP) THEN
  ASM_REWRITE_TAC[ht_tg_a_post] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM (DISJ_CASES_TAC o check(is_disj o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN MATCH_MP_TAC HT_TG_A_AFTER THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BS_STATIC THEN MAP_EVERY EXISTS_TAC
      [vsubst [ht_at_ctx,`ctx:int64`] `ht_proof_regions ctx cells ends room limit`;`u:x86state`] THEN
    ASM_REWRITE_TAC[HT_STORE_FOOTPRINT];
    MATCH_MP_TAC HT_TG_SUB_EFFECT THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN
    ASM_REWRITE_TAC[ht_tg_a_writes]]);;

let HT_TG_A_OR_FAIL = prove
 (`!tag fresh pending. tag = word 65 ==>
    ht_tg_route tag fresh pending =
      (if val fresh <= 1 /\ pending = word 0 then 162 else 61)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ht_tg_route;GSYM NOT_LE] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[ARITH] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_TG_A_START = prove
 (`!ctx ds req s tag.
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\
    ht_tg_status ctx ds req s /\ tag = word 65 ==>
    ht_tg_route tag (read (memory :> bytes64 (word_add ctx (word 392))) s)
                    (read (memory :> bytes64 (word_add ctx (word 152))) s) =
         (if ht_full_replaceable req then 162 else 61)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_TG_STATUS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_SIMP_TAC[HT_TG_A_OR_FAIL]);;

let ht_tg_a_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout
      cells ends room limit policy ds tys tms db prior old pin pins rs p q mark cap labels req.
    ht_theory policy ds /\ 3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\ ht_indexed ds /\
    ht_names_ready ds (MAP SND (MAP FST pins)) /\
    ht_tg_a_site region names live scratch pc stack a bs tbl ctx layout
       cells ends room limit policy ds tys tms db pin pins rs p q cap ==>
    ensures x86
     (\s. read RIP s = word pc /\ ht_tg_status ctx ds req s /\
          ht_tg_a_pre pc stack ra a bs tbl ctx layout cells ends room limit ds tys tms db
            prior old rs p q pin pins mark cap s)
     (ht_tg_a_post stack ra ctx layout policy ds tys tms db labels req prior old rs
        p q pin pins mark cap a bs cells ends room limit)
     (ht_tg_sub_effect T stack ctx (ht_tg_a_writes layout stack p q))`;;

let HT_TG_A_MACHINE = prove
 (ht_tg_a_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_a_pre]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_decode]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_CODE) THEN
  MP_TAC(INST [`word 65:int64`,`tag:int64`] (SPEC_ALL HT_TG_A_START)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  ht_tg_route_call `word 65:int64` THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ht_full_replaceable req` THEN
  FIRST_X_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THENL
   [MP_TAC(SPEC_ALL HT_TG_A_CALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TG_A_PRE THEN EXISTS_TAC `s:x86state` THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TG_EFFECT_STEP THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
    HT_CHAIN_TAC(SPEC_ALL HT_TG_RETURN) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    SUBGOAL_THEN `!s t. ht_sm_return_frame s t ==> ht_claim_regs s t /\ read memory t = read memory s`
      (MP_TAC o SPECL [`t:x86state`;`u:x86state`]) THENL
     [REWRITE_TAC[ht_sm_return_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[ht_claim_regs] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ht_tg_a_post;ht_tg_sub_effect;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
    MATCH_MP_TAC HT_BS_STATIC THEN MAP_EVERY EXISTS_TAC
      [vsubst [ht_at_ctx,`ctx:int64`] `ht_proof_regions ctx cells ends room limit`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_STORE_FOOTPRINT]]);;
