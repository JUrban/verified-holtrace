(* The two calls use the rows in opposite order on A and D. The
   instance used in a claim must be the exact original scheme. *)
needs "../../proof/bijcore_code.ml";;

let ht_bc_row = new_definition
 `ht_bc_row rs types q name ty s <=>
    ht_ba_name rs q name s /\
    types (val(read (memory :> bytes64 (word_add q (word 24))) s)) ty`;;

let HT_BC_TYPES = prove
 (`!ctx nb tb mb names types nodes s. ht_ba_graph ctx nb tb mb names types nodes s ==>
      ht_codes types /\ ht_codes nodes`,
  REWRITE_TAC[ht_ba_graph;ht_goal_graph;HT_DAG_GRAPH;ht_graph] THEN MESON_TAC[]);;

let HT_BC_TYPE = prove
 (`!ctx nb tb mb names types nodes s rs q name ty id actual.
    ht_ba_graph ctx nb tb mb names types nodes s /\
    ht_bc_row rs types q name ty s /\ types (val id) actual /\
    id = read (memory :> bytes64 (word_add q (word 24))) s ==> actual = ty`,
  REWRITE_TAC[ht_bc_row] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ht_codes] o CONJUNCT1 o MATCH_MP HT_BC_TYPES) THEN
  ASM_MESON_TAC[]);;

let ht_bc_peel_spec =
 `!pc stack ctx nb tb mb names types nodes i q w j p rs name ty tm second.
    nodes (val i) tm ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijcore_mc /\ read RIP s = word(pc+100) /\
          read RSP s = word_sub stack (word 40) /\
          read (memory :> bytes64 (word_sub stack (word 40))) s =
             word(pc+(if second then 41 else 16)) /\
          read RBX s = ctx /\ read R8 s = i /\ read RSI s = (if second then w else q) /\
          ht_ba_graph ctx nb tb mb names types nodes s /\ ht_bc_saved stack q w j p s /\
          ht_bc_row rs types (if second then w else q) name ty s)
     (\s. read RSP s = word_sub stack (word 32) /\
          (read RIP s = word(pc+93) \/
           read RIP s = word(pc+(if second then 57 else 31)) /\
           ?arg. tm = Comb (Var (ht_const name) ty) arg /\ nodes (val(read R8 s)) arg))
     ht_dh_post`;;

let ht_bc_ro = [ht_bc_saved;ht_dh_post;ht_claim_regs;READ_COMPONENT_COMPOSE;bytes_loaded];;

let HT_BC_PEEL = prove
 (ht_bc_peel_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BC_APP_BYTES) THEN
  let row = `if second then w:int64 else q` in
  MP_TAC(INST [`pc+100`,`pc:num`;`word_sub stack (word 40):int64`,`stack:int64`;
    `word(pc+(if second then 41 else 16)):int64`,`ra:int64`;row,`q:int64`]
    (SPEC_ALL HT_BIJAPP_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_bc_row]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs])) THEN
  let expected = `read (memory :> bytes64 (word_add (if second then w else q) (word 24))) s` in
  HT_CHAIN_TAC(INST [`read RAX t`,`result:int64`;`read RCX t`,`ty:int64`;expected,`expected:int64`]
    (SPEC_ALL HT_BC_GATE)) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_bc_ro) THEN ASM_REWRITE_TAC (ht_bc_ro @ ht_bc_offsets);ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs] o MATCH_MP HT_BC_GATE_FRAME)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC (ht_bc_offsets @ [ht_dh_post;ht_claim_regs]) THEN DISJ2_TAC THEN
  FIRST_ASSUM (MP_TAC o check(is_disj o concl)) THEN
  REWRITE_TAC[ASSUME `~(read RAX t = word 0)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `actual:type` (X_CHOOSE_THEN `arg:term` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `arg:term` THEN ASM_REWRITE_TAC[term_INJ] THEN
  MATCH_MP_TAC(INST [row,`q:int64`;`read RCX t`,`id:int64`] (SPEC_ALL HT_BC_TYPE)) THEN
  ASM_REWRITE_TAC[]);;

let HT_BC_ARG = prove
 (`!ctx nb tb mb names types nodes s id x y.
    ht_ba_graph ctx nb tb mb names types nodes s /\ nodes (val(id:int64)) x /\ nodes (val id) y ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ht_codes] o CONJUNCT2 o MATCH_MP HT_BC_TYPES) THEN
  ASM_MESON_TAC[]);;

let ht_bc_end_spec =
 `!pc stack ra ctx nb tb mb names types nodes id q w j p xs var x r.
    nodes (val id) x /\ nodes (val j) r /\
    LENGTH xs = 1 /\ ht_symbol (MAP val (xs:byte list)) = SOME var ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijcore_mc /\ read RIP s = word(pc+57) /\
          read RSP s = word_sub stack (word 32) /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read R8 s = id /\ ht_ba_graph ctx nb tb mb names types nodes s /\
          ht_bc_saved stack q w j p s /\ ht_input s p xs)
     (\s. read RIP s = word(pc+93) /\ read RSP s = word_sub stack (word 32) \/
          read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ x = r /\ ?ty. r = Var (ht_user var) ty))
     ht_dh_post`;;

let HT_BC_END = prove
 (ht_bc_end_spec,
  REWRITE_TAC[ensures;HT_SYMBOL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPEC_ALL HT_BC_VAR) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_ba_graph]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs] o MATCH_MP HT_BC_BRANCH_FRAME)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_dh_post;ht_claim_regs];ALL_TAC] THEN
  SUBGOAL_THEN `x:term = r` ASSUME_TAC THENL
   [MATCH_MP_TAC (INST [`r:term`,`y:term`] (SPEC_ALL HT_BC_ARG)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BC_VAR_BYTES) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ba_graph]) THEN
  SUBGOAL_THEN `ht_goal_graph nb tb mb names types nodes t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_GOAL_GRAPH_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(INST [`pc+171`,`pc:num`;`var:string`,`name:string`;`HD "v"`,`c:char`;`word 118:int64`,`k:int64`;
    `j:int64`,`i:int64`;`r:term`,`l:term`;`read R9 t`,`r:int64`] (SPEC_ALL HT_DEFHEAD)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[HD;ht_ascii] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    DISCH_THEN HT_CHAIN_TAC] THENL
   [(let rs = ASSUME `LENGTH(xs:byte list) = 1`::ht_mf_mem in
    RULE_ASSUM_TAC (REWRITE_RULE rs) THEN ASM_REWRITE_TAC rs);ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[ht_dh_post;ht_claim_regs] THEN STRIP_TAC THEN
  ht_dh_pass THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN
  ASM_REWRITE_TAC[ht_user]);;
