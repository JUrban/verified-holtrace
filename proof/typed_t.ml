(* The successful subset-t return has the exact published formula,
   including its named binders, ready for the declaration cursor. *)
needs "../../proof/typed_t_frame.ml";;

let ht_tg_t_spec =
 `!pc stack ra layout rs q prior old us vs req ds policy db cells ends used room limit tbl a bs names.
    ht_tg_t_site pc stack layout rs cells ends room limit a bs tbl /\
    used <= room /\ LENGTH db <= limit /\ ALL (ht_in_language ds) vs /\ LENGTH vs < 2 EXP 64 /\
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\ LENGTH bs < 2 EXP 64 - 1 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_typedgate_mc /\ read RIP s = word pc /\
          read RDX s = word 116 /\ ht_tg_decode stack ra (FST layout) tbl a bs s /\
          read (memory :> bytes64 (word_add (FST layout) (word 128))) s = word(LENGTH vs) /\
          ht_bp_state layout rs q prior old us vs req ds cells ends used room limit db s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ read (memory :> bytes64 (word_add (FST layout) (word 400))) s = word 116 /\
           used < room /\ LENGTH db < limit /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word(SUC(LENGTH db)) /\
           read (memory :> bytes64 (word_add (FST layout) (word 392))) s = word 0 /\
           ?tm. ht_exact_claim ds req tm /\
                ht_full_record policy (CONS 116 (MAP val bs)) (ds,us,vs,db,names,req) =
                SOME(ds,us,vs,CONS ([],tm) db,names,HIdle) /\
                ht_archive cells ends (SUC used) vs (CONS ([],tm) db) s))
     (ht_tg_t_effect stack (FST layout) cells ends room limit)`;;

let HT_TG_T_MACHINE = prove
 (ht_tg_t_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_T_SPACE) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_CODE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_decode]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_bp_state]) THEN
  MP_TAC(INST [ht_at_ctx,`ctx:int64`] (SPEC_ALL HT_TG_T_START)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  let inst tm = vsubst [ht_at_ctx,`ctx:int64`] tm in
  HT_CHAIN_TAC(SPECL [`pc:num`;ht_at_ctx;`word 116:int64`;
    inst `read (memory :> bytes64 (word_add ctx (word 392))) s`;
    inst `read (memory :> bytes64 (word_add ctx (word 152))) s`] HT_TG_ROUTE) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
  MP_TAC(SPECL [`pc:num`;ht_at_ctx;`word 116:int64`;`T`] HT_TG_LOG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(HT_CHAIN_TAC o REWRITE_RULE[])] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`word(LENGTH(vs:term list)):int64`,`n:int64`] (SPEC_ALL HT_TG_T_STAGE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tg_decode])] THEN
  MP_TAC(INST [ht_at_ctx,`ctx:int64`] (SPEC_ALL HT_TG_AFTER_LOG)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(INST [`pc+5827`,`pc:num`] (SPEC_ALL HT_BIJTHEOREM_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TG_T_KEEP THEN EXISTS_TAC `s:x86state` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) ASSUME_TAC) THEN
  MP_TAC(INST [ht_at_ctx,`ctx:int64`;`u:x86state`,`t:x86state`;`v:x86state`,`u:x86state`] (SPEC_ALL HT_TG_T_TAG)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TG_T_EFFECT THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;
