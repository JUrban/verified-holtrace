(* The complete payload of a t record under a pending subset
   request. A successful return consumes the request, independent of
   any choice the caller might make about the claimed theorem. *)
needs "../../proof/bijtheorem_code.ml";;

let ht_bijtheorem_spec =
 `!pc stack ra layout rs q prior old us vs req ds policy db cells ends used room limit tbl a bs names.
    ht_bp_site (pc+337) stack layout rs cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ALL (ht_in_language ds) vs /\ LENGTH vs < 2 EXP 64 /\
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\ LENGTH bs < 2 EXP 64 - 1 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
      [(word pc,337);(a,LENGTH bs);(tbl,512);(stack,8)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijtheorem_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = FST layout /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add (FST layout) (word 128))) s = word(LENGTH vs) /\
          read (memory :> bytes64 (word_add (FST layout) (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
          ht_bp_state layout rs q prior old us vs req ds cells ends used room limit db s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ used < room /\ LENGTH db < limit /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word(SUC(LENGTH db)) /\
           read (memory :> bytes64 (word_add (FST layout) (word 392))) s = word 0 /\
           ?tm. ht_exact_claim ds req tm /\
                ht_full_record policy (CONS 116 (MAP val bs)) (ds,us,vs,db,names,req) =
                SOME(ds,us,vs,CONS ([],tm) db,names,HIdle) /\
                ht_archive cells ends (SUC used) vs (CONS ([],tm) db) s))
     (ht_bp_effect stack (FST layout) cells ends room limit)`;;

let HT_BIJTHEOREM_MACHINE = prove
 (ht_bijtheorem_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BT_CODE) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BT_TAIL) THEN
  MP_TAC(INST [ht_at_ctx,`ctx:int64`;`LENGTH(vs:term list)`,`n:num`] (SPEC_ALL HT_BT_DECODE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_BT_KEEP)) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)))) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_BP_FAIL THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OP_TERM) THEN
  MP_TAC(INST [`pc+337`,`pc:num`;`p:term`,`tm:term`] (SPEC_ALL HT_BIJPUBLISH_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BP_LIVE THEN EXISTS_TAC `s:x86state` THEN
    ASM_REWRITE_TAC[ht_bp_live];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN (vsubst [ht_at_ctx,`ctx:int64`] `ht_bp_effect stack ctx cells ends room limit s u`)
     ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BT_EFFECT THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `p:term` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BT_RECORD THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;
