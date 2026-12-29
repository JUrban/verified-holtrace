(* The caller has decoded a single claim argument. Resolve its
   pending request through the installed directory, including old D
   references separated from their A by later declarations. *)
needs "../../proof/bijselect_code.ml";;

let HT_BS_RESOLVE = prove
 (`!ctx ds req s rs prior vs q.
    ht_dr_pending ctx ds req s /\ ht_bij_store rs prior vs q (FILTER ht_subset_entry ds) s ==>
    ?i rep n k a b params pred.
       i < LENGTH(FILTER ht_subset_entry ds) /\ (rep \/ i = 0) /\
       read (memory :> bytes64 (word_add ctx (word 392))) s =
         (if rep then word(3+i) else word 2) /\
       req = HIntroduce (HSubset n k a b params pred) (ht_bj_fact rep k a b params pred) /\
       MEM (HSubset n k a b params pred) ds /\
       ht_bij_row rs prior vs (word_add q (word(64*i))) (HSubset n k a b params pred) s`,
  REWRITE_TAC[ht_dr_pending] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `d:ht_entry`
    (X_CHOOSE_THEN `rep:bool` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DR_MEMBER) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_dr_row]) THEN
  SUBGOAL_THEN `ht_bij_row rs prior vs (word_add q (word(64*i))) d s` ASSUME_TAC THENL
   [MP_TAC(INST [`vs:term list`,`tms:term list`;`FILTER ht_subset_entry ds`,`ds:ht_entry list`]
      (SPEC_ALL HT_BIJ_EL)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  DISCH_THEN(DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_subset_entry;HT_DR_FACT]) THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`rep:bool`;`a0:string`;`a1:num`;`a2:string`;`a3:string`;
    `a4:string list`;`a5:term`] THEN ASM_REWRITE_TAC[]);;

let HT_BS_STATIC = prove
 (`!rs P s t. ht_footprint rs P /\ P s /\ read memory t = read memory s ==> P t`,
  REWRITE_TAC[ht_footprint] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_agrees;READ_COMPONENT_COMPOSE]);;

let ht_exact_claim = new_definition
 `ht_exact_claim ds req tm <=> ?d. MEM d ds /\ req = HIntroduce d tm`;;

let ht_bijselect_spec =
 `!pc stack ra layout rs q prior old us vs slot tm req ds policy db.
    ht_bj_space (pc+43) stack layout rs /\ ht_slot vs slot tm /\ slot < 2 EXP 64 /\
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijselect_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = FST layout /\ read RAX s = word slot /\ ht_dr_pending (FST layout) ds req s /\
          read (memory :> bytes64 (word_add (FST layout) (word 480))) s = q /\
          ht_known prior old layout us vs s /\ ht_bij_store rs prior vs q (FILTER ht_subset_entry ds) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_full_claim policy ds db req [] tm /\
           ht_exact_claim ds req tm))
     (ht_bc_frame stack)`;;

let HT_BIJSELECT_MACHINE = prove
 (ht_bijselect_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [ht_at_ctx,`ctx:int64`] (SPEC_ALL HT_BS_RESOLVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN
   (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `rep:bool` (X_CHOOSE_THEN `n:string`
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `a:string` (X_CHOOSE_THEN `b:string`
     (X_CHOOSE_THEN `params:string list` (X_CHOOSE_THEN `pred:term`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))))))) ] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BS_CODE) THEN
  let inst tm = vsubst [ht_at_ctx,`ctx:int64`] tm in
  MP_TAC(INST [ht_at_ctx,`ctx:int64`;inst `ht_bj_tm ctx slot s`,`packed:int64`;
    inst `read (memory :> bytes64 (word_add ctx (word 120))) s`,`slots:int64`] (SPEC_ALL HT_BS_SELECT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_bj_tm];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs] o MATCH_MP HT_BS_KEEP)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BS_TAIL) THEN
  MP_TAC(INST [`pc+43`,`pc:num`;`word_add q (word(64*i)):int64`,`q:int64`;`slot:num`,`i:num`]
     (SPEC_ALL HT_BIJCLAIM_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC(REWRITE_RULE(ht_bj_tm::ht_mf_mem)) THEN ASM_REWRITE_TAC(ht_bj_tm::ht_mf_mem) THEN
    CONJ_TAC THEN MATCH_MP_TAC HT_BS_STATIC THENL
     [EXISTS_TAC (mk_comb(`ht_regions`,ht_chn_layout));EXISTS_TAC `rs:(int64#num)list`] THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT;HT_BIJ_ROW_FOOTPRINT];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THENL [ALL_TAC;SUBGOAL_THEN
    `ht_exact_claim ds (HIntroduce (HSubset n k a b params pred) (ht_bj_fact rep k a b params pred)) tm` ASSUME_TAC THENL
     [REWRITE_TAC[ht_exact_claim] THEN EXISTS_TAC `HSubset n k a b params pred` THEN ASM_REWRITE_TAC[];ALL_TAC]] THEN
  TRY(UNDISCH_THEN `tm = ht_bj_fact rep k a b params pred` (K ALL_TAC)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN ht_bj_join `t:x86state`);;
