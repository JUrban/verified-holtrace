(* The read-only EOF path of the general fixed-arity driver. *)
needs "../../proof/goal_return.ml";;

let ht_goal_view = new_definition
 `ht_goal_view ctx tms s <=>
    LENGTH tms < 2 EXP 64 /\
    ?nb tb mb names types nodes slots ws.
       read (memory :> bytes64 ctx) s = nb /\
       read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
       read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
       read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
       ht_goal_graph nb tb mb names types nodes s /\
       ht_entries (ht_reference types nodes) tms ws /\ ht_arena slots ws s`;;

let HT_GOAL_VIEW = prove
 (`!layout us vs s. ht_space layout /\ ht_decls layout us vs s
                    ==> ht_goal_view (FST layout) vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_decls;ht_names_store;ht_types_store;ht_terms_store;
      ht_name_fields;ht_type_fields;ht_term_fields;ht_dictionary;ht_goal_view;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_entries] o
       check (fun th -> can (term_match [] `ht_entries (ht_reference types nodes) vs tms`) (concl th))) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[UNWIND_THM1;UNWIND_THM2;RIGHT_EXISTS_AND_THM] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_goal_graph] THEN
    ASSUM_LIST (MAP_EVERY ASSUME_TAC o mapfilter (MATCH_MP HT_STORAGE_READS)) THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`ks:int64 list`;`ts:int64 list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    EXISTS_TAC `tms:int64 list` THEN ASM_REWRITE_TAC[]]);;

let ht_proof_store = new_definition
 `ht_proof_store ctx cells ends room limit tms db s <=>
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\ LENGTH db <= limit /\
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
    ?used. used <= room /\ ht_archive cells ends used tms db s`;;

let ht_at_end = new_definition
 `ht_at_end pc stack ctx ra tms db s <=>
    bytes_loaded s (word pc) ht_target_mc /\ read RSP s = stack /\
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
    ht_goal_view ctx tms s /\
    ?cells ends room limit. ht_proof_store ctx cells ends room limit tms db s`;;

let HT_AT_END_MEMORY = prove
 (`!pc stack ctx ra tms db s t. read RSP t = read RSP s /\ read memory t = read memory s /\
      ht_at_end pc stack ctx ra tms db s ==> ht_at_end pc stack ctx ra tms db t`,
  REWRITE_TAC[ht_at_end;ht_proof_store;ht_archive;ht_boundary;ht_interval;ht_goal_view;
              ht_goal_graph;ht_key_reads;ht_arena;bytes_loaded;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN ASM_REWRITE_TAC[]);;

let ht_end_spec =
 `!pc stack ctx ra mem tms db.
    ~(LENGTH db = 0) ==>
    hoare x86
     (\s. ht_at_end pc stack ctx ra tms db s /\ read memory s = mem /\
          read RIP s = word pc /\ read RDI s = ctx /\ read RSI s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read memory s = mem /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
           ht_lookup db 0 =
           SOME([],Comb (Abs "p" Bool (Var "p" Bool)) (Var "p" Bool) === Var "p" Bool)))`;;

let HT_END = prove
 (ht_end_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "end") STRIP_ASSUME_TAC) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`word 0:int64`] HT_TARGET_ROUTE) THENL
   [USE_THEN "end" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_at_end]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  SUBGOAL_THEN `ht_at_end pc stack ctx ra tms db u` MP_TAC THENL
   [MATCH_MP_TAC HT_AT_END_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_at_end;ht_proof_store;ht_goal_view] THEN STRIP_TAC THEN
  MP_TAC (SPEC `LENGTH (db:(term list#term)list)` num_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  MP_TAC (SPEC_ALL HT_TARGET_LAST) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[hoare] THEN DISCH_THEN(MP_TAC o SPEC `u:x86state`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `LENGTH (db:(term list#term)list) = SUC i`]) THEN
  UNDISCH_THEN `read RSP u = read RSP s` (K ALL_TAC) THEN ASM_REWRITE_TAC[]);;

let HT_END_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RDI;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
          ==> read RSP t = read RSP s /\ read memory t = read memory s`,
  HT_READ_FRAME_TAC);;

let ht_claims_eof_spec =
 `!pc stack ctx ra mem tys tms db ns pending wait.
    hoare x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word pc /\ read RBX s = ctx /\ read RDX s = word 0 /\
          read memory s = mem /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
          (wait = word 0 <=> pending = NONE) /\
          ht_at_end (pc+632) stack ctx ra tms db s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read memory s = mem /\
          ht_drive_verdict
            ([],Comb (Abs "p" Bool (Var "p" Bool)) (Var "p" Bool) === Var "p" Bool)
            (ht_finish_state (tys,tms,db,ns,pending)) (read RAX s))`;;

let HT_CLAIMS_EOF = prove
 (ht_claims_eof_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`word 0:int64`;`pc:num`] HT_CLAIMS_ENTRY) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  SUBGOAL_THEN `ht_at_end (pc+632) stack ctx ra tms db u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AT_END_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`wait:int64`;
                      `word(LENGTH(db:(term list#term)list)):int64`] HT_CLAIMS_END) THENL
   [UNDISCH_THEN `read memory s = mem` (K ALL_TAC) THEN
    UNDISCH_THEN `ht_at_end (pc+632) stack ctx ra tms db s`
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_end]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_END_FRAME)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC; DISCH_TAC THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_CLAIMS_REJECT) THENL
     [UNDISCH_THEN `read memory s = mem` (K ALL_TAC) THEN
      UNDISCH_THEN `ht_at_end (pc+632) stack ctx ra tms db s`
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_end]) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_GOAL_FAIL_FRAME)) THEN
      MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_drive_verdict]]] THEN
  SUBGOAL_THEN `~(LENGTH(db:(term list#term)list) = 0) /\ pending:ht_rule option = NONE`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_at_end (pc+632) stack ctx ra tms db v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AT_END_MEMORY THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC (SPECL [`pc+632`;`stack:int64`;`ctx:int64`;`ra:int64`;`mem:int64->byte`;
      `tms:term list`;`db:(term list#term)list`] HT_END) THEN
  ASM_REWRITE_TAC[hoare;ht_drive_verdict;ht_finish_state] THEN DISCH_THEN(MP_TAC o SPEC `v:x86state`) THEN
  ASM_REWRITE_TAC[]);;
