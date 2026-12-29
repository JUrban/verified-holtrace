(* The comparison routine from entry through return. No well-formedness
   assumption on the supplied 16-bit stream is needed. *)
needs "../outer-proof/expect_loop.ml";;

let HT_EX_BEGIN_KEEP = prove
 (`!s t. (MAYCHANGE [RIP;RAX;RDX;RSI;R11;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read memory t = read memory s /\ read RSP t = read RSP s /\ read RDI t = read RDI s`,
  REWRITE_TAC[SOME_FLAGS] THEN HT_READ_FRAME_TAC);;

let HT_EX_RETURN_KEEP = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read memory t = read memory s`,
  REWRITE_TAC[SOME_FLAGS] THEN HT_READ_FRAME_TAC);;

let HT_EX_RA = prove
 (`!stack ra s t. read (memory :> bytes64 stack) s = ra /\
     ht_protected [(ht_visit_area stack,3145728)] s t ==>
     read (memory :> bytes64 stack) t = ra`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`[(ht_visit_area stack,3145728)]`;`s:x86state`;`t:x86state`;`stack:int64`;`8`]
    HT_PROTECTED_WORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ht_visit_area] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0;ARITH]);;

let HT_EX_ROOT = prove
 (`!names types nodes packed p.
     nodes (val(word_ushr (packed:int64) 32)) p ==>
     ht_ex_refs names types nodes [(64,word_ushr packed 32)] (ht_expected_term p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_refs] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`ht_expected_term p`;`[]:num list`] THEN
  REWRITE_TAC[APPEND_NIL;ht_ex_ref;ARITH_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[VAL_WORD_USHR;RDIV_LT_EQ;EXP_EQ_0;ARITH_EQ] THEN
    MP_TAC(SPEC `packed:int64` VAL_BOUND_64) THEN ARITH_TAC;
    EXISTS_TAC `p:term` THEN ASM_REWRITE_TAC[]]);;

let ht_expect_spec =
 `!pc stack ctx ra ptr ws names types nodes packed p.
    nodes (val(word_ushr packed 32)) p ==>
    ensures x86
     (\s. read RIP s = word pc /\ read RSP s = stack /\ read RDI s = ctx /\ read RAX s = packed /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_add ctx (word 352))) s = ptr /\
          read (memory :> bytes64 (word_add ctx (word 360))) s = word(LENGTH ws) /\
          ht_ex_site pc ctx stack ptr ws names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ MAP val ws = ht_expected_term p))
     (ht_visit_post stack)`;;

let HT_EXPECT = prove
 (ht_expect_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(MATCH_MP HT_EX_SITE h) THEN LABEL_TAC "site" h) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`stack:int64`;`packed:int64`;`ptr:int64`;
    `LENGTH(ws:int16 list)`] HT_EX_BEGIN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_EX_BEGIN_KEEP)) THEN
  HT_EX_THEN_TAC(SPECL [`ws:int16 list`;`pc:num`;`ctx:int64`;`stack:int64`;`ptr:int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `[(64,word_ushr (packed:int64) 32)]`;`ht_expected_term p`;`u:x86state`] HT_EX_LOOP) THENL
   [ASM_SIMP_TAC[ht_ex_ready;ht_ex_stack;ht_ex_cursor;FST;SND;LENGTH;HT_EX_ROOT;ARITH] THEN
    REMOVE_THEN "site" (MP_TAC o REWRITE_RULE[ht_ex_site;ht_protected;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_ex_site;ht_protected;READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN REWRITE_TAC[ht_ex_exit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uv")
    (fun h -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS h)) THEN LABEL_TAC "ok" (last(CONJUNCTS h)))) THEN
  SUBGOAL_THEN `ht_protected [(ht_visit_area stack,3145728)] s v` ASSUME_TAC THENL
   [REMOVE_THEN "uv" MP_TAC THEN ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_EX_RA (CONJ h k)))) THEN
  REMOVE_THEN "site" (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP (last(CONJUNCTS(REWRITE_RULE[ht_ex_site] h))) k)))) THEN
  let finish ok =
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;ok] HT_EX_RETURN) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o MATCH_MP HT_EX_RETURN_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_visit_post;ht_claim_regs] THEN
    UNDISCH_TAC `ht_protected [(ht_visit_area stack,3145728)] s v` THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] in
  REMOVE_THEN "ok" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [finish `F`;finish `T`]);;
