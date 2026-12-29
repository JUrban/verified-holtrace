(* The three calls use identical save and restore sequences. A zero
   comparison result selects the next candidate, or rejects on the last. *)
needs "../outer-proof/opaque_call.ml";;
needs "../../proof/axiom_read.ml";;

let ht_xa_desc = new_definition
 `ht_xa_desc ctx k = word_add ctx (word(408+16*k)):int64`;;

let ht_xa_split =
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
    (ARITH_RULE `k < 3 ==> k = 0 \/ k = 1 \/ k = 2`));;

let HT_XA_PUSH = prove
 (`!pc stack ctx i k. k < 3 /\
    nonoverlapping (word_sub stack (word 16),16) (word pc,3578) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc + (3494+23*k)) /\ read RSP s = stack /\
          read RBX s = ctx /\ read RAX s = word i)
     (\s. read RIP s = word(pc+740) /\ read RSP s = word_sub stack (word 16) /\
          read RSI s = ht_xa_desc ctx k /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word i /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc + (3507+23*k)))
     (ht_oc_push_frame stack)`,
  REWRITE_TAC[ht_oc_push_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN ht_xa_split THEN
  REWRITE_TAC[ht_xa_desc;ARITH] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1;2;3] THEN HT_PAIR_STACK_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_ADD;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV);;

let HT_XA_POP = prove
 (`!pc stack i v k. k < 3 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc + (3507+23*k)) /\ read RSP s = word_sub stack (word 8) /\
          read RAX s = v /\ read (memory :> bytes64 (word_sub stack (word 8))) s = word i)
     (\s. read RSP s = stack /\ read R14 s = word i /\
          (if v = word 0 then
             if k = 2 then read RIP s = word(pc+3573)
             else read RIP s = word(pc + (3494+23*SUC k)) /\ read RAX s = word i
           else read RIP s = word(pc+3560)))
     ht_oc_pop_frame`,
  REWRITE_TAC[ht_oc_pop_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ht_xa_split THEN
  REWRITE_TAC[ARITH] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC [1;2] THEN
  ht_og_branch `v:int64 = word 0` 3 THENL
   [X86_STEPS_TAC HT_OG_EXEC [4];ALL_TAC;X86_STEPS_TAC HT_OG_EXEC [4];ALL_TAC;ALL_TAC;ALL_TAC] THEN
  HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_xa_ready = new_definition
 `ht_xa_ready pc entry stack ctx desc nb tb mb ptr ws names types nodes tms s <=>
    word entry:int64 = word_sub (word pc) (word 8494) /\
    LENGTH ws < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ALL (nonoverlapping (ht_oc_area stack,3146120))
      [(word pc,3578);(ctx,408);(word entry,316);(desc,16)] /\
    (!u. ht_protected [(ht_oc_area stack,3146120)] s u ==>
      bytes_loaded u (word pc) ht_opaquegate_mc /\ bytes_loaded u (word entry) ht_expect_mc /\
      read (memory :> bytes64 ctx) u = nb /\
      read (memory :> bytes64 (word_add ctx (word 32))) u = tb /\
      read (memory :> bytes64 (word_add ctx (word 64))) u = mb /\
      read (memory :> bytes64 (desc)) u = ptr /\
      read (memory :> bytes64 (word_add (desc) (word 8))) u = word(LENGTH ws) /\
      ht_goal_graph nb tb mb names types nodes u /\ ht_ex_words ptr ws u /\
      (!i x. ht_slot tms i x ==> nodes (val(word_ushr (ht_og_slot ctx i u) 32)) x))`;;

let HT_XA_MEM = prove
 (`!pc entry stack ctx desc nb tb mb ptr ws names types nodes tms s t ra.
    ht_xa_ready pc entry stack ctx desc nb tb mb ptr ws names types nodes tms s /\
    ht_oc_push_frame stack s t /\ read (memory :> bytes64 (word_sub stack (word 16))) t = ra ==>
    ht_om_mem pc entry (word_sub stack (word 16)) ra nb tb mb ptr ws names types nodes t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_xa_ready;ht_om_mem;ALL] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_PUSH_KEEP) THEN
  UNDISCH_THEN `word entry:int64 = word_sub (word pc) (word 8494)` (fun h ->
    CONJ_TAC THENL [ACCEPT_TAC h;ALL_TAC]) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_oc_area]) THEN REWRITE_TAC[ht_visit_area] THEN NONOVERLAPPING_TAC;
    X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_RESTORE) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `u:x86state`) THEN ANTS_TAC THENL
     [MATCH_MP_TAC HT_OC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;


let ht_xa_compare_spec =
 `!pc entry stack ctx nb tb mb ptr ws names types nodes tms i k p.
    i < LENGTH tms /\ k < 3 /\ ht_slot tms i p ==>
    ensures x86
     (\s. ht_xa_ready pc entry stack ctx (ht_xa_desc ctx k) nb tb mb ptr ws names types nodes tms s /\
          read RIP s = word(pc + (3494+23*k)) /\ read RSP s = stack /\
          read RBX s = ctx /\ read RAX s = word i)
     (\s. read RSP s = stack /\ read R14 s = word i /\
          ((if k = 2 then read RIP s = word(pc+3573)
            else read RIP s = word(pc + (3494+23*SUC k)) /\ read RAX s = word i) \/
           read RIP s = word(pc+3560) /\ MAP val ws = ht_expected_term p))
     (ht_oc_saved stack)`;;

let HT_XA_COMPARE = prove
 (ht_xa_compare_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (tl(CONJUNCTS(REWRITE_RULE[ht_xa_ready;ALL]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_xa_ready`) h))))) THEN
  FIRST_ASSUM (MP_TAC o SPEC `s:x86state`) THEN ANTS_TAC THENL [REWRITE_TAC[ht_protected];STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`i:num`;`k:num`] HT_XA_PUSH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OC_TOP THEN ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_PUSH_KEEP) THEN
  SUBGOAL_THEN `ht_protected [(ht_oc_area stack,3146120)] s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ht_protected];ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o SPEC `t:x86state`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`entry:num`;`word_sub stack (word 16):int64`;
    `word(pc+(3507+23*k)):int64`;`ctx:int64`;`ht_xa_desc ctx k`;`word i:int64`;
    `read (memory :> bytes64 (word_add ctx (word 120))) t`;`ht_og_slot ctx i t`;
    `nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`;`ws:int16 list`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;`p:term`] HT_OM_MATCH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_OC_BELOW THEN ASM_REWRITE_TAC[];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ht_claim_regs](ASSUME `ht_claim_regs s t`)) THEN
    ASM_REWRITE_TAC[ht_og_slot] THEN
    MATCH_MP_TAC HT_XA_MEM THEN MAP_EVERY EXISTS_TAC
      [`ctx:int64`;`ht_xa_desc ctx k`;`tms:term list`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ht_od_accept;
      WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`] h)))
    ASSUME_TAC) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_om_saved] (check (fun th ->
    fst(strip_comb(concl th)) = `ht_om_saved`) h))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_RESTORE) THEN
  SUBGOAL_THEN `ht_protected [(ht_oc_area stack,3146120)] s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `ht_protected [(ht_oc_area stack,3146120)] s u`)
    o SPEC `u:x86state`) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`i:num`;`read RAX u`;`k:num`] HT_XA_POP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_oc_saved stack s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OC_SAVED THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN ASM_MESON_TAC[]);;
