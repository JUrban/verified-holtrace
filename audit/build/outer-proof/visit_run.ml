(* The complete visit fragment. Rejection returns directly to the
   publisher, success continues in the validator. *)
needs "../outer-proof/visit_loop.ml";;

let ht_visit_area = new_definition
 `ht_visit_area stack = word_sub stack (word 3145728):int64`;;

let ht_visit_post = new_definition
 `ht_visit_post stack s t <=>
    ht_claim_regs s t /\ ht_protected [(ht_visit_area stack,3145728)] s t`;;

let HT_VISIT_OPEN_KEEP = prove
 (`!s t. (MAYCHANGE [RIP;RBP;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> ht_claim_regs s t /\ read RSP t = read RSP s /\ read RDI t = read RDI s /\
        read RSI t = read RSI s /\ read RCX t = read RCX s /\ read R10 t = read R10 s /\
        read R11 t = read R11 s /\ read RDX t = read RDX s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_VISIT_BEFORE = prove
 (`!stack s t. read memory t = read memory s /\ ht_claim_regs s t ==>
    ht_visit_post stack s t`,
  REWRITE_TAC[ht_visit_post;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_VISIT_AFTER = prove
 (`!stack s t u. ht_visit_post stack s t /\ ht_visit_post stack t u ==>
    ht_visit_post stack s u`,
  REWRITE_TAC[ht_visit_post;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_VISIT_RA = prove
 (`!stack s t. ht_visit_post stack s t ==>
     read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_visit_post;ht_visit_area;ht_protected;ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`stack:int64`;`8`]) THEN ANTS_TAC THENL
   [NONOVERLAPPING_TAC;REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]]);;

let ht_visit_run_spec =
 `!pc stack ctx ra base nodes b v slots p e hs.
    nodes (val b) v /\ (?x ty. v = Var x ty) ==>
    ensures x86
     (\s. ht_visit_site pc base nodes (ht_visit_area stack) s /\
          read RIP s = word pc /\ read RSP s = stack /\ read RDI s = ctx /\
          read (memory :> bytes64 stack) s = ra /\
          read R11 s = b /\ read R10 s = slots /\ read RDX s = base /\
          read RSI s = p /\ read RCX s = e /\
          (!t. ht_protected [(ht_visit_area stack,3145728)] s t ==>
               ht_visit_list nodes slots p e hs t))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+140) /\ read RSP s = stack /\ read RDI s = ctx /\
          ALL (\t. ~ht_occurs t v) (ht_local_list hs))
     (ht_visit_post stack)`;;

let HT_VISIT_RUN = prove
 (ht_visit_run_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_VISIT_SITE) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`] HT_VISIT_OPEN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o MATCH_MP HT_VISIT_OPEN_KEEP)) THEN
  SUBGOAL_THEN `ht_visit_post stack s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_VISIT_BEFORE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_visit_loc pc base nodes (ht_visit_area stack) b slots p e hs u` ASSUME_TAC THENL
   [REWRITE_TAC[ht_visit_loc;ht_visit_state] THEN ASM_REWRITE_TAC[GSYM ht_visit_area] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HT_VISIT_ADVANCE THEN EXISTS_TAC `s:x86state` THEN
      ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE];
      FIRST_X_ASSUM (fun th -> MP_TAC (check (fun th -> is_forall(concl th)) th)) THEN
      ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`base:int64`;`nodes:num->term->bool`;`ht_visit_area stack`;
      `b:int64`;`v:term`;`slots:int64`;`e:int64`] HT_VISIT_LIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(HT_CHAIN_TAC o SPECL [`hs:term list`;`p:int64`])] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "result")
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_done;ht_visit_regs])) THEN
  SUBGOAL_THEN `ht_visit_post stack s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `u:x86state` THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[ht_visit_post];ALL_TAC] THEN
  REMOVE_THEN "result" (DISJ_CASES_THEN STRIP_ASSUME_TAC)
   THENL
   [SUBGOAL_THEN `bytes_loaded t (word pc) ht_visit_mc` ASSUME_TAC THENL
     [(let site = ASSUME `ht_visit_site pc base nodes (ht_visit_area stack) s` in
      let pr = ASSUME `ht_visit_post stack s t` in
      ACCEPT_TAC (CONJUNCT1(MATCH_MP (SPEC `t:x86state` (el 2 (CONJUNCTS
       (REWRITE_RULE[ht_visit_site] site)))) (CONJUNCT2 (REWRITE_RULE[ht_visit_post] pr)))));
      ALL_TAC] THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_VISIT_RA o check (fun th ->
      concl th = `ht_visit_post stack s t`)) THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_VISIT_REJECT) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o MATCH_MP HT_SETNO_FRAME)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VISIT_BEFORE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN REWRITE_TAC[ht_local_list;ALL_MAP;o_DEF] THEN
    UNDISCH_TAC `ALL (\t. ~VFREE_IN v t) hs` THEN
    UNDISCH_TAC `(nodes:num->term->bool) (val (b:int64)) v /\ (?x ty. v = Var x ty)` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[HT_LOCAL_FREE;MEM]]);;
