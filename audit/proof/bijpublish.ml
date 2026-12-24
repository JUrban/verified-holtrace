(* The physical theorem archive receives exactly the selected slot
   and the abstract database gains the corresponding checked fact. *)
needs "../../proof/bijpublish_frame.ml";;

let ht_bijpublish_spec =
 `!pc stack ra layout rs q prior old us vs i tm req ds policy db cells ends used room limit.
    ht_bp_site pc stack layout rs cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ht_slot vs i tm /\ i < 2 EXP 64 /\ 3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 ==>
    ensures x86
     (\s. ht_bp_live pc stack ra layout rs q prior old us vs req ds cells ends used room limit db s /\
          read RIP s = word pc /\ read RSP s = stack /\ read RAX s = word i)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_full_claim policy ds db req [] tm /\
           ht_exact_claim ds req tm /\
           used < room /\ LENGTH db < limit /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word(SUC(LENGTH db)) /\
           read (memory :> bytes64 (word_add (FST layout) (word 392))) s = word 0 /\
           ht_archive cells ends (SUC used) vs (CONS ([],tm) db) s))
     (ht_bp_effect stack (FST layout) cells ends room limit)`;;

let ht_bp_move z =
  MP_TAC(INST [z,`t:x86state`] (SPEC_ALL HT_BP_LIVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_bp_live])];;

let ht_bp_exit valid =
  HT_CHAIN_TAC(REWRITE_RULE[] (INST [valid,`ok:bool`] (SPEC_ALL HT_BP_CLOSE))) THENL
   [ASM_REWRITE_TAC ht_pa_offsets;ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BP_POP_FRAME)) THEN
  MP_TAC(SPEC_ALL HT_BP_JOIN) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC];;

let HT_BIJPUBLISH_MACHINE = prove
 (ht_bijpublish_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BP_SPACE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_bp_live]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BP_CODE) THEN
  MP_TAC(SPEC_ALL HT_BP_OPEN) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[GSYM ht_bp_ws] o MATCH_MP HT_BP_PUSH_FRAME)) THEN
  ht_bp_move `t:x86state` THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BP_SELECT o
    check (vfree_in `t:x86state` o concl)) THEN
  MP_TAC(INST [`pc+99`,`pc:num`;`word_sub stack (word 16):int64`,`stack:int64`;
    `word(pc+6):int64`,`ra:int64`;`i:num`,`slot:num`] (SPEC_ALL HT_BIJSELECT_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ht_bp_state]) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HT_BP_SAVED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(INST [`t:x86state`,`s:x86state`;`u:x86state`,`t:x86state`] (SPEC_ALL HT_BP_LIVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_bp_live];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_bp_live])] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BP_CODE o check (vfree_in `u:x86state` o concl)) THEN
  STRIP_TAC THENL
   [ht_bp_exit `F` THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BP_FAIL THEN ASM_REWRITE_TAC[];
    ht_bp_exit `T`] THEN
  ht_bp_move `v:x86state` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BP_TAIL o check (vfree_in `v:x86state` o concl)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_bp_site]) THEN
  MP_TAC(INST [`pc+14`,`pc:num`;ht_at_ctx,`ctx:int64`;`vs:term list`,`tms:term list`;`tm:term`,`p:term`]
       (SPEC_ALL HT_FACT_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_bp_state] o check (vfree_in `v:x86state` o concl)) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BP_EFFECT THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[]);;
