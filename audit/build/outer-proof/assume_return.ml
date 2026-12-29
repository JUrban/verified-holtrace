(* From archive and typed declaration store to the U rule. *)
needs "../outer-proof/assume.ml";;

let HT_ASSUME_SHAPE_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RAX;RDX;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read RSP t = read RSP s /\ read RDI t = read RDI s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_ASSUME_TEST_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_ASSUME_REJECT_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_assume_rule_spec =
 `!pc stack ctx ra cells ends used tms db slots types nodes ws n nb tb mb names left x h p.
    n < 2 EXP 64 /\ used < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types nodes) tms ws /\ LENGTH db = n /\ ht_slot tms left x ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_assume_mc /\
          read RIP s = word pc /\ read RDI s = ctx /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = word 85 /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word left /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          ht_archive cells ends used tms (CONS (h,p) db) s /\ ht_arena slots ws s /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_direct (HAssume x) db h p))
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;


let HT_ASSUME_RULE = prove
 (ht_assume_rule_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_ASSUME_LOOKUP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `start:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "two"))))) THEN
  SUBGOAL_THEN `left < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_slot] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) = "ht_slot")) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ht_reference types nodes x
    (read (memory :> bytes64 (word_add slots (word(8*left)))) s)` (LABEL_TAC "operand") THENL
   [MATCH_MP_TAC (ISPECL [`tms:term list`;`ht_reference types nodes`;`ws:int64 list`;
        `slots:int64`;`s:x86state`;`left:num`;`x:term`] HT_SLOT_READ) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  HT_CHAIN_TAC (SPECL [`pc:num`;`ctx:int64`;`word 85:int64`] HT_ASSUME_ROUTE) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[])
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  MP_TAC (SPECL [`pc:num`;`ctx:int64`;`ends:int64`;`n:num`;`word start:int64`;
    `word used:int64`] HT_ASSUME_SHAPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_boundary;bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_boundary;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_ASSUME_SHAPE_FRAME)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC; DISCH_TAC THEN HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`]
      HT_ASSUME_REJECT) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_ASSUME_REJECT_FRAME)) THEN
      MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs]]] THEN
  USE_THEN "two" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  let w = `read (memory :> bytes64 (word_add slots (word(8*left)))) s` in
  let k = subst [w,`w:int64`] `read (memory :> bytes64
                  (ht_key_addr tb (word_zx (word_zx (w:int64):int32)))) s` in
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`cells:int64`;`slots:int64`;
    `tb:int64`;`start:num`;`left:num`;w;`ht_claim_word cells slots start s`;
    `ht_claim_word cells slots (start+1) s`;k;
    `read (memory :> bytes64 (word_add cells (word(8*start)))) s`;
    `read (memory :> bytes64 (word_add cells (word(8*(start+1))))) s`] HT_ASSUME_TEST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_claim_word;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_ASSUME_TEST_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_claim_regs] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN
  MATCH_MP_TAC (SPECL [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`s:x86state`;`x:term`;`a:term`;
      `p:term`;w;`db:(term list#term)list`] HT_ASSUME_CLAIM) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
