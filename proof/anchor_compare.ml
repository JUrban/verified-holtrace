(* The exact named comparator is the original opaque-gate call at
   offset 740. The call site is in the new 147-byte suffix. *)
needs "../../proof/anchor_read.ml";;
needs "../outer-proof/opaque_call.ml";;

let ht_an_scratch = new_definition
 `ht_an_scratch stack = (word_sub stack (word 49536):int64,49536)`;;

let HT_AN_JOIN = prove
 (`!stack s t u.
    ht_protected [(word_sub stack (word 8),8)] s t /\
    ht_protected [(ht_om_area (word_sub stack (word 8)),49528)] t u ==>
    ht_protected [ht_an_scratch stack] s u`,
  REWRITE_TAC[ht_an_scratch;ht_om_area;ht_protected;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `read (memory :> bytes(a,n)) t` THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  NONOVERLAPPING_TAC);;

let ht_an_ready = new_definition
 `ht_an_ready pc oldpc entry stack ra ctx pin n nb tb mb ptr ws names types nodes tms s <=>
    word entry:int64 = word_sub (word oldpc) (word 8494) /\
    word pc:int64 = word(oldpc+10535) /\ LENGTH ws < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ALL (nonoverlapping (ht_an_scratch stack))
      [(word pc,147);(word oldpc,3578);(ctx,512);(word entry,316);(pin,16)] /\
    ALL (nonoverlapping (word_add ctx (word 496),16)) [(word pc,147);(stack,8)] /\
    (!u. ht_protected [ht_an_scratch stack] s u ==>
      bytes_loaded u (word pc) ht_anchor_mc /\ bytes_loaded u (word oldpc) ht_opaquegate_mc /\
      bytes_loaded u (word entry) ht_expect_mc /\ read (memory :> bytes64 stack) u = ra /\
      ht_an_cursor ctx pin (SUC n) u /\
      read (memory :> bytes64 ctx) u = nb /\
      read (memory :> bytes64 (word_add ctx (word 32))) u = tb /\
      read (memory :> bytes64 (word_add ctx (word 64))) u = mb /\
      read (memory :> bytes64 pin) u = ptr /\
      read (memory :> bytes64 (word_add pin (word 8))) u = word(LENGTH ws) /\
      ht_goal_graph nb tb mb names types nodes u /\ ht_ex_words ptr ws u /\
      (!i x. ht_slot tms i x ==> nodes (val(word_ushr (ht_og_slot ctx i u) 32)) x))`;;

let HT_AN_MEM = prove
 (`!pc oldpc entry stack ra ctx pin n nb tb mb ptr ws names types nodes tms s t.
    ht_an_ready pc oldpc entry stack ra ctx pin n nb tb mb ptr ws names types nodes tms s /\
    ht_an_fetch_frame stack s t /\
    read (memory :> bytes64 (word_sub stack (word 8))) t = word(pc+121) ==>
    ht_om_mem oldpc entry (word_sub stack (word 8)) (word(pc+121)) nb tb mb ptr ws names types nodes t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_an_ready;ht_om_mem;ALL] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (tl(CONJUNCTS h)) THEN
     CONJ_TAC THENL [ACCEPT_TAC(hd(CONJUNCTS h));ALL_TAC]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AN_FETCH_KEEP) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_an_scratch]) THEN REWRITE_TAC[ht_visit_area] THEN NONOVERLAPPING_TAC;
    X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `u:x86state`) THEN ANTS_TAC THENL
     [MATCH_MP_TAC HT_AN_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`[(ht_om_area (word_sub stack (word 8)),49528)]`;`t:x86state`;`u:x86state`;
      `word_sub stack (word 8):int64`;`8`] HT_PROTECTED_WORDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ht_om_area] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;ARITH]]);;

let HT_AN_SPACE = prove
 (`!pc oldpc entry stack ra ctx pin n nb tb mb ptr ws names types nodes tms s.
    ht_an_ready pc oldpc entry stack ra ctx pin n nb tb mb ptr ws names types nodes tms s ==>
    nonoverlapping (word pc,147) (word_sub stack (word 8),8) /\
    ALL (nonoverlapping (word_sub (word_sub stack (word 8)) (word 376),376))
        [(word oldpc,3578);(ctx,408);(pin,16)] /\
    word_sub (word pc) (word 9795):int64 = word(oldpc+740)`,
  REWRITE_TAC[ht_an_ready;ALL;ht_an_scratch] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN ASM_REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let ht_anchor_saved = new_definition
 `ht_anchor_saved stack s t <=> ht_claim_regs s t /\ ht_protected [ht_an_scratch stack] s t`;;

let ht_an_compare_spec =
 `!pc oldpc entry stack ra ctx pin n nb tb mb ptr ws names types nodes tms cells ends db used tm.
    SUC used < 2 EXP 64 /\ SUC(LENGTH db) < 2 EXP 64 ==>
    ensures x86
     (\s. ht_an_ready pc oldpc entry stack ra ctx pin n nb tb mb ptr ws names types nodes tms s /\
          read RIP s = word(pc+74) /\ read RSP s = stack /\ read RAX s = word 1 /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          ht_archive cells ends (SUC used) tms (CONS ([],tm) db) s)
     (\s. read RIP s = word(pc+121) /\ read RSP s = stack /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ MAP val ws = ht_expected_term tm))
     (ht_anchor_saved stack)`;;

let HT_AN_COMPARE = prove
 (ht_an_compare_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AN_SPACE) THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (tl(tl(CONJUNCTS(REWRITE_RULE[ht_an_ready]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_an_ready`) h)))))) THEN
  MP_TAC(SPEC_ALL HT_AN_ARCHIVE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (MP_TAC o SPEC `s:x86state`) THEN ANTS_TAC THENL
   [REWRITE_TAC[ht_protected];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_an_cursor])] THEN
  MP_TAC(INST [`SUC(LENGTH(db:(term list#term)list))`,`n:num`] (SPEC_ALL HT_AN_FETCH)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AN_FETCH_KEEP) THEN
  SUBGOAL_THEN `ht_protected [ht_an_scratch stack] s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AN_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[ht_protected];ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o SPEC `t:x86state`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`oldpc:num`;`entry:num`;`word_sub stack (word 8):int64`;
    `word(pc+121):int64`;`ctx:int64`;`pin:int64`;`word i:int64`;
    `read (memory :> bytes64 (word_add ctx (word 120))) t`;`ht_og_slot ctx i t`;
    `nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`;`ws:int16 list`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;`tm:term`] HT_OM_MATCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ht_claim_regs](ASSUME `ht_claim_regs s t`)) THEN
    ASM_REWRITE_TAC[ht_og_slot] THEN MATCH_MP_TAC HT_AN_MEM THEN
    MAP_EVERY EXISTS_TAC [`ra:int64`;`ctx:int64`;`pin:int64`;`n:num`;`tms:term list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ht_od_accept] h)))
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_om_saved])) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y:int64 = x`;ht_anchor_saved] THEN
  CONJ_TAC THENL [RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs]) THEN ASM_REWRITE_TAC[ht_claim_regs];
    MATCH_MP_TAC HT_AN_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;
