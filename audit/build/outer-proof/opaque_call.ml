(* The C and t paths each save the decoded term slot, pass an equation
   descriptor to the same comparator, then restore the slot into R14. *)
needs "../outer-proof/opaque_publish.ml";;

let ht_oc_push_frame = new_definition
 `ht_oc_push_frame stack =
    MAYCHANGE [RIP;RSP;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16))]`;;

let HT_OC_PUSH_KEEP = prove
 (`!stack s t. ht_oc_push_frame stack s t ==>
    ht_claim_regs s t /\ ht_protected [(word_sub stack (word 16),16)] s t /\ read RAX t = read RAX s`,
  REWRITE_TAC[ht_oc_push_frame;ht_claim_regs] THEN HT_PROTECT_TAC);;

let ht_oc_pin = new_definition
 `ht_oc_pin intro pin = if intro then word_add pin (word 16):int64 else word_sub pin (word 16)`;;

let ht_oc_push_spec =
 `!intro pc stack ctx pin i n.
    ALL (nonoverlapping (word_sub stack (word 16),16)) [(word pc,3578);(ctx,408);(ht_oc_pin intro pin,16)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc + (if intro then 502 else 631)) /\ read RSP s = stack /\
          read RBX s = ctx /\ read RAX s = word i /\
          read (memory :> bytes64 (word_add (ht_oc_pin intro pin) (word 8))) s = n /\
          (if intro then read R15 s = pin else read (memory :> bytes64 (word_add ctx (word 376))) s = pin))
     (\s. read RIP s = word(pc + (if n = word 0 then (if intro then 2565 else 2510) else 740)) /\ read RSP s = word_sub stack (word 16) /\
          read RSI s = (if intro then word_add pin (word 16) else word_sub pin (word 16)) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word i /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc + (if intro then 512 else 648)))
     (ht_oc_push_frame stack)`;;

let HT_OC_PUSH = prove
 (ht_oc_push_spec,
  REWRITE_TAC[ALL;ht_oc_push_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `intro:bool` THEN
  REWRITE_TAC[ht_oc_pin;WORD_RULE `word_add (word_add s (word 16)) (word 8):int64 = word_add s (word 24)`] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THENL
   [X86_STEPS_TAC HT_OG_EXEC (1--5);X86_STEPS_TAC HT_OG_EXEC (1--5)] THEN
  ht_og_branch `n:int64 = word 0` 6 THEN
  HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_oc_pop_frame = new_definition
 `ht_oc_pop_frame = MAYCHANGE [RIP;RSP;R14;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_OC_POP_KEEP = prove
 (`!s t. ht_oc_pop_frame s t ==> ht_claim_regs s t /\ read memory t = read memory s`,
  REWRITE_TAC[ht_oc_pop_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_oc_pop_spec =
 `!intro pc stack i v.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc + (if intro then 512 else 648)) /\ read RSP s = word_sub stack (word 8) /\
          read RAX s = v /\ read (memory :> bytes64 (word_sub stack (word 8))) s = word i)
     (\s. read RSP s = stack /\ read R14 s = word i /\
          (if v = word 0 then read RIP s = word(pc+737)
           else read RIP s = word(pc + (if intro then 523 else 655))))
     ht_oc_pop_frame`;;

let HT_OC_POP = prove
 (ht_oc_pop_spec,
  REWRITE_TAC[ht_oc_pop_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN
  ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC [1;2] THEN
  ht_og_branch `v:int64 = word 0` 3 THEN HT_PAIR_STACK_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_oc_area = new_definition
 `ht_oc_area stack = word_sub stack (word 3146120):int64`;;

let ht_oc_saved = new_definition
 `ht_oc_saved stack s t <=>
    ht_claim_regs s t /\ ht_protected [(ht_oc_area stack,3146120)] s t`;;

let HT_OC_JOIN = prove
 (`!stack s t u.
    ht_protected [(word_sub stack (word 16),16)] s t /\
    ht_protected [(ht_om_area (word_sub stack (word 16)),3146104)] t u ==>
    ht_protected [(ht_oc_area stack,3146120)] s u`,
  REWRITE_TAC[ht_oc_area;ht_om_area;ht_protected;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `read (memory :> bytes(a,n)) t` THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  NONOVERLAPPING_TAC);;

let HT_OC_SAVED = prove
 (`!stack s t u v.
    ht_oc_push_frame stack s t /\ ht_om_saved (word_sub stack (word 16)) t u /\
    ht_oc_pop_frame u v ==> ht_oc_saved stack s v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP HT_OC_PUSH_KEEP)
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_om_saved])
      (STRIP_ASSUME_TAC o MATCH_MP HT_OC_POP_KEEP))) THEN
  REWRITE_TAC[ht_oc_saved] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs]) THEN ASM_REWRITE_TAC[ht_claim_regs];
    MP_TAC(SPECL [`stack:int64`;`s:x86state`;`t:x86state`;`u:x86state`] HT_OC_JOIN) THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]]);;

let HT_OC_RESTORE = prove
 (`!stack s t. ht_protected [(ht_om_area (word_sub stack (word 16)),3146104)] s t ==>
    read (memory :> bytes64 (word_sub stack (word 16))) t =
    read (memory :> bytes64 (word_sub stack (word 16))) s /\
    read (memory :> bytes64 (word_sub stack (word 8))) t =
    read (memory :> bytes64 (word_sub stack (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`[(ht_om_area (word_sub stack (word 16)),3146104)]`;`s:x86state`;`t:x86state`;
    `word_sub stack (word 16):int64`;`16`] HT_PROTECTED_WORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ht_om_area] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_same_words] THEN DISCH_THEN(fun h -> MAP_EVERY (MP_TAC o C SPEC h) [`0`;`8`]) THEN
  REWRITE_TAC[WORD_ADD_0;ARITH;WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 =
    word_sub s (word 8)`] THEN MESON_TAC[]);;

let ht_oc_ready = new_definition
 `ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s <=>
    word entry:int64 = word_sub (word pc) (word 8494) /\
    LENGTH ws < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ALL (nonoverlapping (ht_oc_area stack,3146120))
      [(word pc,3578);(ctx,408);(word entry,316);(ht_oc_pin intro pin,16)] /\
    (!u. ht_protected [(ht_oc_area stack,3146120)] s u ==>
      bytes_loaded u (word pc) ht_opaquegate_mc /\ bytes_loaded u (word entry) ht_expect_mc /\
      read (memory :> bytes64 ctx) u = nb /\
      read (memory :> bytes64 (word_add ctx (word 32))) u = tb /\
      read (memory :> bytes64 (word_add ctx (word 64))) u = mb /\
      read (memory :> bytes64 (word_add ctx (word 376))) u = pin /\
      read (memory :> bytes64 (ht_oc_pin intro pin)) u = ptr /\
      read (memory :> bytes64 (word_add (ht_oc_pin intro pin) (word 8))) u = word(LENGTH ws) /\
      ht_goal_graph nb tb mb names types nodes u /\ ht_ex_words ptr ws u /\
      (!i x. ht_slot tms i x ==> nodes (val(word_ushr (ht_og_slot ctx i u) 32)) x))`;;

let HT_OC_MEM = prove
 (`!intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s t ra.
    ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
    ht_oc_push_frame stack s t /\ read (memory :> bytes64 (word_sub stack (word 16))) t = ra ==>
    ht_om_mem pc entry (word_sub stack (word 16)) ra nb tb mb ptr ws names types nodes t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_oc_ready;ht_om_mem;ALL] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_PUSH_KEEP) THEN
  UNDISCH_THEN `word entry:int64 = word_sub (word pc) (word 8494)` (fun h ->
    CONJ_TAC THENL [ACCEPT_TAC h;ALL_TAC]) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_oc_area]) THEN REWRITE_TAC[ht_visit_area] THEN NONOVERLAPPING_TAC;
    X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_RESTORE) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `u:x86state`) THEN ANTS_TAC THENL
     [MATCH_MP_TAC HT_OC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;

let ht_oc_compare_spec =
 `!intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms i goal.
    i < LENGTH tms /\ MAP val ws = ht_expected_term goal ==>
    ensures x86
     (\s. ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
          read RIP s = word(pc + (if intro then 502 else 631)) /\ read RSP s = stack /\
          read RBX s = ctx /\ read RAX s = word i /\ (intro ==> read R15 s = pin))
     (\s. read RSP s = stack /\ read R14 s = word i /\
          (read RIP s = word(pc+737) \/
           read RIP s = word(pc + (if intro then 523 else 655)) /\ ht_slot tms i goal))
     (ht_oc_saved stack)`;;

let HT_OC_BELOW = prove
 (`!stack (p:int64) n. nonoverlapping (ht_oc_area stack,3146120) (p,n)
    ==> nonoverlapping (word_sub (word_sub stack (word 16)) (word 376),376) (p,n)`,
  REWRITE_TAC[ht_oc_area] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_OC_TOP = prove
 (`!stack (p:int64) n. nonoverlapping (ht_oc_area stack,3146120) (p,n)
    ==> nonoverlapping (word_sub stack (word 16),16) (p,n)`,
  REWRITE_TAC[ht_oc_area] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_OC_NONEMPTY = prove
 (`!ws:int16 list. !goal. LENGTH ws < 2 EXP 64 /\ MAP val ws = ht_expected_term goal ==>
    ~(word(LENGTH ws):int64 = word 0)`,
  SUBGOAL_THEN `!goal. ~(ht_expected_term goal = [])` ASSUME_TAC THENL
   [MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_expected_term;NOT_CONS_NIL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;VAL_WORD_0;LENGTH_EQ_NIL] THEN
  ASM_MESON_TAC[MAP]);;

let HT_OC_COMPARE = prove
 (ht_oc_compare_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (tl(CONJUNCTS(REWRITE_RULE[ht_oc_ready;ALL]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_oc_ready`) h))))) THEN
  FIRST_ASSUM (MP_TAC o SPEC `s:x86state`) THEN ANTS_TAC THENL [REWRITE_TAC[ht_protected];STRIP_TAC] THEN
  MP_TAC(SPECL [`intro:bool`;`pc:num`;`stack:int64`;`ctx:int64`;`pin:int64`;`i:num`;`word(LENGTH (ws:int16 list)):int64`] HT_OC_PUSH) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_OC_TOP THEN
    ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[MATCH_MP
   (SPECL [`ws:int16 list`;`goal:term`] HT_OC_NONEMPTY)
   (CONJ (ASSUME `LENGTH(ws:int16 list) < 2 EXP 64`)
     (ASSUME `MAP val (ws:int16 list) = ht_expected_term goal`))] h))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_PUSH_KEEP) THEN
  SUBGOAL_THEN `ht_protected [(ht_oc_area stack,3146120)] s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ht_protected];ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o SPEC `t:x86state`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  let p = `EL (LENGTH(tms:term list)-1-i) tms` in
  SUBGOAL_THEN `ht_slot tms i (EL (LENGTH(tms:term list)-1-i) tms)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_slot];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`entry:num`;`word_sub stack (word 16):int64`;
    `word(pc+(if intro then 512 else 648)):int64`;`ctx:int64`;`ht_oc_pin intro pin`;`word i:int64`;
    `read (memory :> bytes64 (word_add ctx (word 120))) t`;`ht_og_slot ctx i t`;
    `nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`;`ws:int16 list`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;p] HT_OM_MATCH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_OC_BELOW THEN ASM_REWRITE_TAC[];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ht_claim_regs](ASSUME `ht_claim_regs s t`)) THEN
    ASM_REWRITE_TAC[ht_og_slot;GSYM ht_oc_pin] THEN
    MATCH_MP_TAC HT_OC_MEM THEN MAP_EVERY EXISTS_TAC
      [`intro:bool`;`ctx:int64`;`pin:int64`;`tms:term list`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ht_od_accept;
      ASSUME `MAP val (ws:int16 list) = ht_expected_term goal`;HT_EXPECT_INJ;
      WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`] h)))
    ASSUME_TAC) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_om_saved] (check (fun th ->
    fst(strip_comb(concl th)) = `ht_om_saved`) h))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OC_RESTORE) THEN
  SUBGOAL_THEN `ht_protected [(ht_oc_area stack,3146120)] s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `ht_protected [(ht_oc_area stack,3146120)] s u`)
    o SPEC `u:x86state`) THEN
  HT_CHAIN_TAC(SPECL [`intro:bool`;`pc:num`;`stack:int64`;`i:num`;`read RAX u`] HT_OC_POP) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_oc_saved stack s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OC_SAVED THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[ht_slot] THEN ASM_MESON_TAC[]);;
