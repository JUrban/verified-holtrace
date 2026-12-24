(* The shared R and B validator through RET. *)
needs "../outer-proof/rb_terms.ml";;

let HT_RB_LOAD_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RAX;RDX;RCX;R9;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read RSP t = read RSP s /\ read RDI t = read RDI s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_EQUATION_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX;R8;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read R11 t = read R11 s /\ read RDI t = read RDI s /\ read RDX t = read RDX s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_RB_RETURN_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX;R8;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_rb_rule_spec =
 `!pc stack ctx ra cells ends used tms db slots types nodes ws n nb tb mb names left x h p op.
    (op = word 82 \/ op = word 66) /\
    n < 2 EXP 64 /\ used < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types nodes) tms ws /\ LENGTH db = n /\ ht_slot tms left x ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_rb_mc /\
          read RIP s = word pc /\ read RDI s = ctx /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = op /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word left /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          ht_archive cells ends used tms (CONS (h,p) db) s /\ ht_arena slots ws s /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_direct (if op = word 82 then HRefl x else HBeta x) db h p))
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;


(* Both the literal and the cached paths decode one claim slot and
   destruct its equation before checking the two sides. *)
let ht_one_equation_tac route shape reject load equation offset =
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "op") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_RB_LOOKUP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `start:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one"))))) THEN
  SUBGOAL_THEN `left < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_slot] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) = "ht_slot")) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ht_reference types nodes x
    (read (memory :> bytes64 (word_add slots (word(8*left)))) s)` (LABEL_TAC "operand") THENL
   [MATCH_MP_TAC (ISPECL [`tms:term list`;`ht_reference types nodes`;`ws:int64 list`;
        `slots:int64`;`s:x86state`;`left:num`;`x:term`] HT_SLOT_READ) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  HT_CHAIN_TAC (SPECL [`pc:num`;`ctx:int64`;`op:int64`] route) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th -> USE_THEN "op" (fun h -> ASSUME_TAC (REWRITE_RULE[h] th)))
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  MP_TAC (SPECL [`pc:num`;`ctx:int64`;`ends:int64`;`n:num`;`word start:int64`;
    `word used:int64`] shape) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_boundary;bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_boundary;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_ASSUME_SHAPE_FRAME)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC; DISCH_TAC THEN HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`]
      reject) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_ASSUME_REJECT_FRAME)) THEN
      MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs]]] THEN
  USE_THEN "one" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  let w = `read (memory :> bytes64 (word_add slots (word(8*left)))) s` in
  MP_TAC (SPECL [`pc:num`;`ctx:int64`;`cells:int64`;`slots:int64`;`mb:int64`;`start:num`;
      `left:num`;w;`read (memory :> bytes64 (word_add cells (word(8*start)))) s`;
      `ht_claim_word cells slots start s`] load) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_claim_word;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_RB_LOAD_FRAME)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP equation) THEN
  MP_TAC (SPECL [offset;`stack:int64`;`ra:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `ht_claim_word cells slots start s`;`p:term`] HT_EQUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN MATCH_MP_TAC HT_GOAL_GRAPH_MEMORY THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `y:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_EQUATION_FRAME)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs];
    ALL_TAC] THEN
  USE_THEN "operand" (fun v -> FIRST_ASSUM (fun g ->
    ASSUME_TAC (MATCH_MP HT_GOAL_ROOT (CONJ g v))));;

let HT_RB_RULE = prove
 (ht_rb_rule_spec,
  ht_one_equation_tac HT_RB_ROUTE HT_RB_SHAPE HT_RB_REJECT HT_RB_LOAD HT_RB_EQUATION `pc+95` THEN
  let id = `word_ushr (read (memory :> bytes64 (word_add slots (word(8*left)))) s) 32` in
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;`op:int64`;id;
    `read R8 y`;`read R9 y`;`x:term`;`l:term`;`r:term`;`p:term`;`db:(term list#term)list`]
    HT_RB_RETURN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE;
       ARITH_RULE `(pc + 95) + 119 = pc + 214`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN MATCH_MP_TAC HT_GOAL_GRAPH_MEMORY THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_RB_RETURN_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_claim_regs] THEN ASM_MESON_TAC[]);;

let ht_rb_validator_tac op =
  REWRITE_TAC[ht_validator;ht_saved_rule;ARITH_EQ;ht_queued;ht_goal_view;ht_proof_store;
              LENGTH;ensures] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:term` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`cells:int64`;`ends:int64`;
    `used:num`;`tms:term list`;`db:(term list#term)list`;`slots:int64`;`types:num->type->bool`;
    `nodes:num->term->bool`;`ws:int64 list`;`LENGTH (db:(term list#term)list)`;
    `nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;`left:num`;`x:term`;
    `h:term list`;`p:term`;op] HT_RB_RULE) THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]];;

let HT_REFLEXIVITY = prove
 (`ht_validator ht_rb_mc 82`, ht_rb_validator_tac `word 82:int64`);;

let HT_BETA_VALIDATOR = prove
 (`ht_validator ht_rb_mc 66`, ht_rb_validator_tac `word 66:int64`);;
