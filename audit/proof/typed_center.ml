(* Meet the primitive, ordinary-definition and type-definition routes
   at the same two readers. The two failure exits return zero. *)
needs "../../proof/typed_cuse.ml";;

let HT_TC_LIFT = prove
 (`!stack s t. ht_protected [(word_sub stack (word 24),24)] s t ==>
    ht_protected (ht_tc_scratch stack) s t`,
  REWRITE_TAC[ht_protected;ALL;ht_tc_scratch] THEN MESON_TAC[]);;

let ht_tc_enter_spec =
 `!pc stack layout a bs rs prior old ds tys tms q tbl.
    ht_tc_room pc stack layout a bs rs /\ LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys < 2 EXP 64 /\
    2 * LENGTH(FILTER ht_subset_entry ds) < 2 EXP 64 /\
    ht_signature ds /\ ALL (ht_type_ok (ht_arity ds)) tys /\
    nonoverlapping (word_sub stack (word 24),24) (tbl,512) ==>
    ensures x86
     (\s. ht_tc_data pc layout a bs rs prior old ds tys tms q s /\
          bytes_loaded s (word pc) ht_opaquegate_mc /\
          (read RIP s = word(pc+126) \/ read RIP s = word(pc+3812)) /\
          read RSP s = stack /\ read RBX s = FST layout /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add (FST layout) (word 104))) s = word(LENGTH tys) /\
          read (memory :> bytes64 (word_add (FST layout) (word 144))) s = tbl /\
          ht_digits tbl s /\ ht_shorts tbl s)
     (\s. ht_oq_selected pc stack (FST layout) a (word(LENGTH bs)) s \/
          read RSP s = stack /\ read RIP s = word(pc+3639) \/
          ht_tc_direct pc stack a bs ds tys tms s)
     (\s t. ht_claim_regs s t /\ ht_protected (ht_tc_scratch stack) s t)`;;

let HT_TC_ENTER = prove
 (ht_tc_enter_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC(ht_tc_room_facts (CONJUNCT1 h)) THEN STRIP_ASSUME_TAC h) THEN
  X_GEN_TAC `s:x86state` THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_tc_data] (CONJUNCT1 h)) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let args = [`pc:num`;`stack:int64`;mk_icomb(`FST:A#B->A`,layout);`a:int64`;`bs:byte list`;
              `tbl:int64`;`LENGTH(tys:type list)`] in
  FIRST_X_ASSUM (DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [MP_TAC(SPECL args HT_OQ_ENTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN ht_og_now THEN ASM_SIMP_TAC[HT_TC_LIFT];ALL_TAC] THEN
  MP_TAC(SPECL args HT_TC_DECIDE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_tc_decision] THEN STRIP_TAC THENL
   [ht_og_now THEN ASM_SIMP_TAC[HT_TC_LIFT];
    ht_og_now THEN ASM_SIMP_TAC[ht_oq_selected;HT_TC_LIFT];ALL_TAC] THEN
  MP_TAC(SPEC_ALL HT_TC_DATA) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(SPEC_ALL HT_TC_USE) THEN ANTS_TAC THENL
   [SUBGOAL_THEN `LENGTH(bs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  ht_og_now THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM (DISJ_CASES_TAC o check (is_disj o concl)) THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs]) THEN ASM_REWRITE_TAC[ht_claim_regs];
    MATCH_MP_TAC HT_OUTER_PROTECTED_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_SIMP_TAC[HT_TC_LIFT]]);;
