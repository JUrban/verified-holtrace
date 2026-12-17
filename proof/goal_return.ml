(* Combine the exact graph statement with the x86 return value. *)
needs "../../proof/goal_terms.ml";;

let HT_GOAL_READS = prove
 (`!nb tb mb packed s. ?outer inner eqk tyk vk nk red fn.
    ht_goal_reads nb tb mb packed outer inner eqk tyk vk nk red fn s`,
  REWRITE_TAC[ht_goal_reads] THEN REPEAT GEN_TAC THEN
  REPEAT(W(fun (_,w) ->
    let _,body = strip_exists w in
    EXISTS_TAC (lhand(hd(conjuncts body)))) THEN REWRITE_TAC[]));;

let ht_goal_return_spec =
 `!pc stack ra ctx nb tb mb names types nodes packed p.
    ht_reference types nodes p packed ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_goal_mc /\
          read RIP s = word pc /\ read RSP s = stack /\ read RDI s = ctx /\
          read RAX s = packed /\ read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            p = (Comb (Abs "p" Bool (Var "p" Bool)) (Var "p" Bool) === Var "p" Bool)))
     (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RSI;R8;R9;R10;R11] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_GOAL_RETURN = prove
 (ht_goal_return_spec,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC (SPEC_ALL HT_GOAL_READS) THEN
  HT_CHAIN_TAC (SPEC_ALL HT_GOAL_CODE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MATCH_MP_TAC (SPEC_ALL HT_GOAL_EXACT) THEN ASM_REWRITE_TAC[]);;

let HT_TARGET_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_target_mc ht_goal_mc 69;;

let HT_TARGET_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RAX;RDX;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
     ==> read RSP t = read RSP s /\ read RDI t = read RDI s /\ read memory t = read memory s`,
  HT_READ_FRAME_TAC);;

let HT_GOAL_GRAPH_MEMORY = prove
 (`!nb tb mb names types nodes s t.
    read memory t = read memory s /\ ht_goal_graph nb tb mb names types nodes s
    ==> ht_goal_graph nb tb mb names types nodes t`,
  REWRITE_TAC[ht_goal_graph;ht_storage;ht_chain;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[]);;

let HT_GOAL_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RSI;R8;R9;R10;R11] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
     ==> read memory t = read memory s`,
  HT_READ_FRAME_TAC);;

let HT_GOAL_FAIL_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
     ==> read memory t = read memory s`,
  HT_READ_FRAME_TAC);;

let HT_ARCHIVE_TARGET = prove
 (`!cells ends used tms db s slots types nodes ws i.
    ht_archive cells ends used tms db s /\ used < 2 EXP 64 /\
    LENGTH tms < 2 EXP 64 /\ ht_entries (ht_reference types nodes) tms ws /\
    ht_arena slots ws s /\ LENGTH db = SUC i ==>
    0 < used /\
    (word used = word_add (ht_boundary ends i s) (word 1) ==>
       ?p. ht_lookup db 0 = SOME([],p) /\
           ht_reference types nodes p (ht_claim_word cells slots (used-1) s))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "db") STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ht_slot (db:(term list#term)list) i (EL 0 db)` MP_TAC THENL
     [ASM_REWRITE_TAC[ht_slot;LT;ARITH_RULE `SUC i - 1 - i = 0`];ALL_TAC] THEN
    STRUCT_CASES_TAC (ISPEC `EL 0 (db:(term list#term)list)` PAIR_SURJECTIVE) THEN
    USE_THEN "db" (fun th -> DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP
      (CONJUNCT2 (REWRITE_RULE[ht_archive] th)))) THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_IDS_LENGTH) THEN ASM_ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC (SPEC_ALL HT_ARCHIVE_END) THEN
    USE_THEN "db" (ASSUME_TAC o REWRITE_RULE[ASSUME `LENGTH (db:(term list#term)list) = SUC i`] o
      CONJUNCT1 o REWRITE_RULE[ht_archive]) THEN
    ASM_REWRITE_TAC[NOT_SUC;SUC_SUB1]]);;

let ht_target_last_spec =
 `!pc stack ctx ra mem cells ends used tms db slots types nodes ws i nb tb mb names.
    SUC i < 2 EXP 64 /\ used < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types nodes) tms ws /\ LENGTH db = SUC i ==>
    hoare x86
     (\s. bytes_loaded s (word pc) ht_target_mc /\ read memory s = mem /\
          read RIP s = word(pc+9) /\ read RDI s = ctx /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC i) /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          ht_archive cells ends used tms db s /\ ht_arena slots ws s /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read memory s = mem /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
           ht_lookup db 0 =
           SOME([],Comb (Abs "p" Bool (Var "p" Bool)) (Var "p" Bool) === Var "p" Bool)))`;;

let HT_TARGET_LAST = prove
 (ht_target_last_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_ARCHIVE_TARGET) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "last")) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TARGET_BYTES) THEN
  MP_TAC (SPECL [`pc:num`;`ctx:int64`;`slots:int64`;`cells:int64`;`ends:int64`;
    `i:num`;`used:num`;`ht_boundary ends i s`;
    `read (memory :> bytes64 (word_add cells (word(8*(used-1))))) s`;
    `ht_claim_word cells slots (used-1) s`] HT_TARGET_LOAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_archive] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_archive`)) THEN
    ASM_REWRITE_TAC[ht_claim_word] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_TARGET_FRAME)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC; DISCH_TAC THEN HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`]
      HT_TARGET_REJECT) THENL
     [UNDISCH_THEN `read memory s = mem` (K ALL_TAC) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_GOAL_FAIL_FRAME)) THEN
      MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]]] THEN
  USE_THEN "last" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  MP_TAC (SPECL [`pc+69`;`stack:int64`;`ra:int64`;`ctx:int64`;`nb:int64`;`tb:int64`;
    `mb:int64`;`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `ht_claim_word cells slots (used-1) s`;`p:term`] HT_GOAL_RETURN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
      ASSUME_TAC (MATCH_MP HT_GOAL_GRAPH_MEMORY (CONJ th h)))) THEN
    UNDISCH_THEN `read memory s = mem` (K ALL_TAC) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_GOAL_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]);;
