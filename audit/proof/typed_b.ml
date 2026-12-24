(* Dispatch through the b parser, interner, publisher and stack restore.
   The private Ind marker remains absent from every public type slot. *)
needs "../../proof/typed_b_frame.ml";;

let HT_TG_EFFECT_STEP = prove
 (`!intro stack ctx writes s t u.
    ht_tg_step s t /\ ht_tg_sub_effect intro stack ctx writes t u ==>
    ht_tg_sub_effect intro stack ctx writes s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_tg_sub_effect]) THEN
  ASM_REWRITE_TAC[ht_tg_sub_effect;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE]);;

let ht_tg_b_spec =
 `!pc stack ra layout prior old us vs ds a bs tbl rs p i policy db names req.
    ht_tg_b_room pc stack layout a bs tbl rs /\ ht_type_slots ds us /\
    ht_signature ds /\ LENGTH (ht_operators ds) < 2 EXP 64 ==>
    ensures x86
     (\s. read RIP s = word pc /\
          ht_tg_b_pre pc stack ra layout prior old us vs ds a bs tbl rs p i s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read (memory :> bytes64 (word_add (FST layout) (word 400))) s = word 98 /\
          ht_tg_b_result layout prior old us vs ds bs rs p i policy db names req s)
     (ht_tg_sub_effect F stack (FST layout)
       (ht_b_writes layout (ht_tg_sp F stack) (ht_tg_buf F stack) 16))`;;

let ht_tg_b_args =
 [`ht_tg_buf F stack`,`arr:int64`;`16`,`n:num`;`pc+746`,`pc:num`;
  `ht_tg_sp F stack`,`stack:int64`;`word(pc+140):int64`,`ra:int64`];;

let HT_TG_B_MACHINE = prove
 (ht_tg_b_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_b_room]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_b_pre]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_decode]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_CODE) THEN
  let inst tm = vsubst [ht_at_ctx,`ctx:int64`] tm in
  HT_CHAIN_TAC(REWRITE_RULE[ht_tg_route] (SPECL [`pc:num`;ht_at_ctx;`word 98:int64`;
    inst `read (memory :> bytes64 (word_add ctx (word 392))) s`;
    inst `read (memory :> bytes64 (word_add ctx (word 152))) s`] HT_TG_ROUTE)) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `r:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`r:x86state`,`t:x86state`] (SPEC_ALL HT_TG_B_PRE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_tg_b_pre])] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_CODE o check (vfree_in `r:x86state` o concl)) THEN
  let args = [`F`,`intro:bool`;ht_at_ctx,`ctx:int64`;`word 98:int64`,`tag:int64`;
              `read R12 r`,`x:int64`;`read R13 r`,`y:int64`] in
  MP_TAC(INST args (SPEC_ALL HT_TG_OPEN_CALL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[ht_tg_launch];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST ht_tg_b_args (SPEC_ALL HT_B_PROPER)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [MATCH_MP_TAC HT_TG_B_STAGE THEN MAP_EVERY EXISTS_TAC
      [`ra:int64`;`read R12 r`;`read R13 r`;`r:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) (STRIP_ASSUME_TAC o REWRITE_RULE[ht_b_frame])) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_called]) THEN
  HT_CHAIN_TAC(INST args (SPEC_ALL HT_TG_RETURN_CALL)) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TG_SAVED THEN
    MAP_EVERY EXISTS_TAC [`ht_b_writes layout (ht_tg_sp F stack) (ht_tg_buf F stack) 16`;`t:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_TG_B_AFTER THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[ht_tg_b_result;ht_tg_graph] THEN
    FIRST_ASSUM (fun h -> MP_TAC (check (is_disj o concl) h)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TG_EFFECT_STEP THEN EXISTS_TAC `r:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_TG_SUB_EFFECT THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN ASM_REWRITE_TAC[]]);;
