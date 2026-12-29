(* The same named comparison serves C and t. Its private context
   contains only the three live dictionary bases and two token fields. *)
needs "../outer-proof/opaque_lookup.ml";;

let ht_om_open_frame = new_definition
 `ht_om_open_frame stack =
    MAYCHANGE [RIP;RSP;RDI;RAX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 368));
               memory :> bytes64 (word_sub stack (word 336));
               memory :> bytes64 (word_sub stack (word 304));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 376))]`;;

let ht_om_open_spec =
 `!pc stack ctx pin i slots packed nb tb mb ptr n.
    ALL (nonoverlapping (word_sub stack (word 376),376))
       [(word pc,3578);(ctx,408);(pin,16)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+740) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RSI s = pin /\ read RAX s = i /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (ht_cell slots (val i))) s = packed /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 pin) s = ptr /\
          read (memory :> bytes64 (word_add pin (word 8))) s = n)
     (\s. read RIP s = word_sub (word pc) (word 8494) /\
          read RSP s = word_sub stack (word 376) /\ read RDI s = word_sub stack (word 368) /\
          read RAX s = packed /\
          read (memory :> bytes64 (word_sub stack (word 376))) s = word(pc+811) /\
          read (memory :> bytes64 (word_sub stack (word 368))) s = nb /\
          read (memory :> bytes64 (word_sub stack (word 336))) s = tb /\
          read (memory :> bytes64 (word_sub stack (word 304))) s = mb /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = ptr /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = n)
     (ht_om_open_frame stack)`;;

let HT_OM_ADDR = prove
 (`!stack:int64.
    word_add (word_sub stack (word 368)) (word 32) = word_sub stack (word 336) /\
    word_add (word_sub stack (word 368)) (word 64) = word_sub stack (word 304) /\
    word_add (word_sub stack (word 368)) (word 352) = word_sub stack (word 16) /\
    word_add (word_sub stack (word 368)) (word 360) = word_sub stack (word 8) /\
    word_sub (word_sub stack (word 368)) (word 8) = word_sub stack (word 376) /\
    word_add (word_sub stack (word 376)) (word 8) = word_sub stack (word 368)`,
  GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

let HT_OM_OPEN = prove
 (ht_om_open_spec,
  REWRITE_TAC[ALL;ht_cell;ht_om_open_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC (1--15) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0;HT_OM_ADDR]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[WORD_ADD;
    WORD_RULE `word_sub (x:int64) (word 8494) = word_add x (word_neg(word 8494))`] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let HT_OM_OPEN_KEEP = prove
 (`!stack s t. ht_om_open_frame stack s t ==>
    ht_claim_regs s t /\ ht_protected [(word_sub stack (word 376),376)] s t`,
  REWRITE_TAC[ht_om_open_frame;ht_claim_regs] THEN HT_PROTECT_TAC);;

let ht_om_close_frame = new_definition
 `ht_om_close_frame =
    MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_OM_CLOSE_KEEP = prove
 (`!s t. ht_om_close_frame s t ==>
    ht_claim_regs s t /\ read RAX t = read RAX s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_om_close_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_OM_CLOSE = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+811) /\
          read RSP s = word_sub stack (word 368) /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8))
     ht_om_close_frame`,
  REWRITE_TAC[ht_om_close_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_add (word_sub s (word 368)) (word 368):int64 = s`]) THEN
  X86_STEPS_TAC HT_OG_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_om_area = new_definition
 `ht_om_area stack = word_sub stack (word 3146104):int64`;;

let ht_om_saved = new_definition
 `ht_om_saved stack s t <=>
    ht_claim_regs s t /\ ht_protected [(ht_om_area stack,3146104)] s t`;;

let HT_OM_JOIN = prove
 (`!stack s t u.
    ht_protected [(word_sub stack (word 376),376)] s t /\
    ht_protected [(ht_visit_area (word_sub stack (word 376)),3145728)] t u ==>
    ht_protected [(ht_om_area stack,3146104)] s u`,
  REWRITE_TAC[ht_om_area;ht_visit_area;ht_protected;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `read (memory :> bytes(a,n)) t` THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  NONOVERLAPPING_TAC);;

let HT_OM_SAVED = prove
 (`!stack s t u v.
    ht_om_open_frame stack s t /\ ht_visit_post (word_sub stack (word 376)) t u /\
    ht_om_close_frame u v ==> ht_om_saved stack s v /\ read RAX v = read RAX u`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP HT_OM_OPEN_KEEP)
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_post])
      (STRIP_ASSUME_TAC o MATCH_MP HT_OM_CLOSE_KEEP))) THEN
  REWRITE_TAC[ht_om_saved] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs]) THEN ASM_REWRITE_TAC[ht_claim_regs];
    MP_TAC(SPECL [`stack:int64`;`s:x86state`;`t:x86state`;`u:x86state`] HT_OM_JOIN) THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]]);;

let ht_om_mem = new_definition
 `ht_om_mem pc entry stack ra nb tb mb ptr ws names types nodes s <=>
    word entry:int64 = word_sub (word pc) (word 8494) /\ LENGTH ws < 2 EXP 64 /\
    nonoverlapping (word entry,316) (ht_visit_area (word_sub stack (word 376)),3145728) /\
    (!u. ht_protected [(ht_om_area stack,3146104)] s u ==>
         bytes_loaded u (word pc) ht_opaquegate_mc /\ read (memory :> bytes64 stack) u = ra /\
         bytes_loaded u (word entry) ht_expect_mc /\ ht_goal_graph nb tb mb names types nodes u /\
         ht_ex_words ptr ws u)`;;

let ht_om_partial = new_definition
 `ht_om_partial stack nb tb mb s <=>
    read (memory :> bytes64 (word_sub stack (word 368))) s = nb /\
    read (memory :> bytes64 (word_sub stack (word 336))) s = tb /\
    read (memory :> bytes64 (word_sub stack (word 304))) s = mb`;;

let HT_OM_PARTIAL = prove
 (`!stack nb tb mb s t.
    ht_om_partial stack nb tb mb s /\
    ht_protected [(ht_visit_area (word_sub stack (word 376)),3145728)] s t ==>
    ht_om_partial stack nb tb mb t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_om_partial] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`[(ht_visit_area (word_sub stack (word 376)),3145728)]`;
    `s:x86state`;`t:x86state`;`word_sub stack (word 368):int64`;`368`] HT_PROTECTED_WORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ht_visit_area] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_same_words] THEN DISCH_THEN(fun h -> MAP_EVERY (MP_TAC o C SPEC h)
    [`0`;`32`;`64`]) THEN ASM_REWRITE_TAC[HT_OM_ADDR;WORD_ADD_0;ARITH] THEN MESON_TAC[]);;

let HT_OM_SITE = prove
 (`!pc entry stack ra nb tb mb ptr ws names types nodes s t.
    ht_om_mem pc entry stack ra nb tb mb ptr ws names types nodes s /\
    ht_om_open_frame stack s t /\ ht_om_partial stack nb tb mb t ==>
    ht_ex_site entry (word_sub stack (word 368)) (word_sub stack (word 376)) ptr ws names types nodes t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_om_mem;ht_ex_site] THEN STRIP_TAC THEN
  UNDISCH_THEN `word entry:int64 = word_sub (word pc) (word 8494)` (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_om_partial](MATCH_MP HT_OM_PARTIAL (CONJ h k))))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OM_OPEN_KEEP) THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `u:x86state`) THEN
  ANTS_TAC THENL [MATCH_MP_TAC HT_OM_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_EX_GRAPH THEN MAP_EVERY EXISTS_TAC [`nb:int64`;`tb:int64`;`mb:int64`] THEN
  ASM_REWRITE_TAC[HT_OM_ADDR]);;

let ht_om_match_spec =
 `!pc entry stack ra ctx pin i slots packed nb tb mb ptr ws names types nodes p.
    ALL (nonoverlapping (word_sub stack (word 376),376))
       [(word pc,3578);(ctx,408);(pin,16)] /\ nodes (val(word_ushr packed 32)) p ==>
    ensures x86
     (\s. ht_om_mem pc entry stack ra nb tb mb ptr ws names types nodes s /\
          read RIP s = word(pc+740) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RSI s = pin /\ read RAX s = i /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (ht_cell slots (val i))) s = packed /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 pin) s = ptr /\
          read (memory :> bytes64 (word_add pin (word 8))) s = word(LENGTH ws))
     (ht_od_accept stack ra (MAP val ws = ht_expected_term p))
     (ht_om_saved stack)`;;

let HT_OM_MATCH = prove
 (ht_om_match_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ht_om_mem]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_om_mem`) h)))) THEN
  FIRST_ASSUM (MP_TAC o SPEC `s:x86state`) THEN
  ANTS_TAC THENL [REWRITE_TAC[ht_protected];STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`pin:int64`;`i:int64`;`slots:int64`;
    `packed:int64`;`nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`;`word(LENGTH (ws:int16 list)):int64`]
    HT_OM_OPEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`entry:num`;`word_sub stack (word 376):int64`;`word_sub stack (word 368):int64`;
    `word(pc+811):int64`;`ptr:int64`;`ws:int16 list`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;`packed:int64`;`p:term`] HT_EXPECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[HT_OM_ADDR] THEN MATCH_MP_TAC HT_OM_SITE THEN
    MAP_EVERY EXISTS_TAC [`pc:num`;`ra:int64`;`nb:int64`;`tb:int64`;`mb:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ht_om_partial];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun h -> MAP_EVERY ASSUME_TAC
     (CONJUNCTS(REWRITE_RULE[HT_OM_ADDR] h))) ASSUME_TAC) THEN
  FIRST_ASSUM (MP_TAC o SPEC `u:x86state`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HT_OM_JOIN THEN EXISTS_TAC `t:x86state` THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OM_OPEN_KEEP) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_visit_post]) THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_OM_CLOSE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stack:int64`;`s:x86state`;`t:x86state`;`u:x86state`;`v:x86state`] HT_OM_SAVED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_od_accept]);;
