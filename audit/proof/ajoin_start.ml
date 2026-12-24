(* The payload pointer and the archive are those in the live checker.
   The reader obtains the first three operands and the whole descriptor. *)
needs "../../proof/ajoin_frame.ml";;

let ht_aj_gate = new_definition
 `ht_aj_gate (region:A->int64#num) names live scratch pc stack a bs tbl ctx layout
    cells ends room limit policy ds tys tms db buf arr k <=>
    ht_aj_site pc stack a bs tbl ctx layout buf arr k /\
    LENGTH tys < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\ LENGTH db < 2 EXP 64 /\
    ht_full_db policy ds db /\
    ht_ah_separate region names live scratch
      (ht_ar_top (word_sub (word_sub stack (word 16)) (word 8))) layout cells ends room limit /\
    ALLPAIRS nonoverlapping (ht_proof_regions (FST layout) cells ends room limit)
      (ht_aj_writes layout stack buf arr k)`;;

let HT_AJ_PROOF_SPACE = prove
 (`!rs layout stack buf arr k. ALLPAIRS nonoverlapping rs (ht_aj_writes layout stack buf arr k) ==>
    ALLPAIRS nonoverlapping rs [(word_sub stack (word 16),16)] /\
    ALLPAIRS nonoverlapping rs (ht_ai_writes (word_sub stack (word 16)) buf k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALLPAIRS nonoverlapping rs (ht_aj_work stack buf arr k)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SUBWRITES_PAIRS THEN EXISTS_TAC `ht_aj_writes layout stack buf arr k` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_subwrites;ht_aj_writes;ALL_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  STRIP_ASSUME_TAC (SPEC_ALL HT_AJ_STACK) THEN CONJ_TAC THEN MATCH_MP_TAC HT_SUBWRITES_PAIRS THEN
  EXISTS_TAC `ht_aj_work stack buf arr k` THEN ASM_REWRITE_TAC[]);;

let HT_AJ_PUSH_LIVE = prove
 (`!stack layout cells ends room limit tys tms db prior old s t.
    ALLPAIRS nonoverlapping (ht_regions layout) [(word_sub stack (word 16),16)] /\
    ALLPAIRS nonoverlapping (ht_proof_regions (FST layout) cells ends room limit)
                            [(word_sub stack (word 16),16)] /\
    ht_protected [(word_sub stack (word 16),16)] s t /\ ht_known prior old layout tys tms s /\
    ht_proof_store (FST layout) cells ends room limit tms db s ==>
    ht_known prior old layout tys tms t /\ ht_proof_store (FST layout) cells ends room limit tms db t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
     [`ht_regions layout`;`[(word_sub stack (word 16):int64,16)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT];
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
     [vsubst [mk_icomb(`FST:A#B->A`,ht_chn_layout),`ctx:int64`]
        `ht_proof_regions ctx cells ends room limit`;
      `[(word_sub stack (word 16):int64,16)]`;`s:x86state`] THEN ASM_REWRITE_TAC[HT_STORE_FOOTPRINT]]);;

let ht_aj_start_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k prior old.
    ht_aj_gate region names live scratch pc stack a bs tbl ctx layout cells ends room limit
      policy ds tys tms db buf arr k ==>
    ensures x86
     (\s. ht_aj_entry pc stack ra arr a bs tbl ctx buf k (LENGTH tys) (LENGTH tms) (LENGTH db) s /\
          ht_known prior old layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s)
     (\s. ht_ai_result (word_sub stack (word 16)) (word(pc+7)) policy ds tys tms db a bs buf k s /\
          ht_known prior old layout tys tms s /\ read R13 s = buf /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = arr)
     (ht_aj_frame layout stack buf arr k)`;;

let HT_AJ_START = prove
 (ht_aj_start_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_aj_gate] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_PROOF_SPACE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aj_site]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_REGION) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o GEN_REWRITE_RULE I [ht_aj_room]) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`LENGTH(tys:type list)`,`nt:num`;`LENGTH(tms:term list)`,`nm:num`;
      `LENGTH(db:((term list)#term)list)`,`nth:num`] (SPEC_ALL HT_AJ_PUSH)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_PUSH_KEEP)) THEN
  MP_TAC(SPEC_ALL HT_AJ_PUSH_LIVE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_KNOWN_DECLS) THEN
  let shift = [`pc+31`,`pc:num`;`word_sub stack (word 16):int64`,`stack:int64`;
    `word(pc+7):int64`,`ra:int64`] in
  MP_TAC(INST shift (SPEC_ALL HT_AINTRO_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST ([`t:x86state`,`s:x86state`;`u:x86state`,`t:x86state`] @ shift) (SPEC_ALL HT_AI_LIVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ai_frame]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ai_entry]) THEN
  SUBGOAL_THEN `ht_known prior old layout tys tms u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
     [`ht_regions layout`;`ht_ai_writes (word_sub stack (word 16)) buf k`;`t:x86state`] THEN
    ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT];ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC
     [`ht_ai_writes (word_sub stack (word 16)) buf k`;`t:x86state`] THEN
    ASM_REWRITE_TAC[ht_ai_writes;ALL] THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
    MATCH_MP_TAC HT_AJ_TRANS THEN EXISTS_TAC `t:x86state` THEN CONJ_TAC THEN
    MATCH_MP_TAC HT_AJ_PRE_FRAME THEN ASM_REWRITE_TAC[]]);;
