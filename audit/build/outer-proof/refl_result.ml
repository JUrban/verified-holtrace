(* The read-only view made available by the projection pass. *)
needs "../outer-proof/refl.ml";;

let ht_complete = new_definition
 `ht_complete ctx named s <=>
    ?cache. read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
      !i j x y. named i x /\ named j y ==>
       (read (memory :> bytes32 (word_add cache (word(4*i)))) s =
        read (memory :> bytes32 (word_add cache (word(4*j)))) s <=> ACONV x y)`;;

let ht_complete_spec =
 `!ctx cap base tbl masks cache wire named types ts nodes ks names s.
    ht_project_live (word_add ctx (word 216)) cap base tbl masks cache wire
      named types ts nodes ks (LENGTH ts) s /\
    ht_dag names types named ts /\ cap < 2 EXP 31 ==> ht_complete ctx named s`;;

let HT_COMPLETE = prove
 (ht_complete_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_project_live;ht_mstore;ht_dictionary;HT_DAG_GRAPH;
       ht_complete;WORD_RULE `word_add (word_add ctx (word 216)) (word 40):int64 =
                               word_add ctx (word 256)`] THEN
  STRIP_TAC THEN EXISTS_TAC `cache:int64` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_CACHE_ALPHA THEN MAP_EVERY EXISTS_TAC
   [`named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`LENGTH(ts:int64 list)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS]);;

let HT_REFL_FINISH_FRAME = prove
 (`!s v. (MAYCHANGE [RIP;RSP;RAX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s v
       ==> read memory v = read memory s /\ ht_claim_regs s v`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_REFL_ALPHA = prove
 (`!x l r p db.
    welltyped x /\ welltyped l /\ ht_wt p /\ typeof p = Bool /\
    p = (l === r) /\ ACONV x l /\ ACONV x r
    ==> ht_direct (HRefl x) db [] p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `typeof l = typeof x` ASSUME_TAC THENL [ASM_MESON_TAC[ACONV_TYPE];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM HT_LOCAL_ACONV]) THEN
  ASM_REWRITE_TAC[ht_direct;ht_emit_claim;HT_IMAGE_BASE;ht_local_list;MAP;PAIRWISE;ALL;
                  HT_IMAGE_EQ;HT_WT] THEN ASM_MESON_TAC[HT_WT]);;

let ht_refl_return_spec =
 `!pc stack ctx ra nodes id lhs rhs x l r p db.
    nodes (val id) x /\ nodes (val lhs) l /\ nodes (val rhs) r /\
    welltyped x /\ welltyped l /\ ht_wt p /\ typeof p = Bool /\ p = (l === r) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_refl_mc /\ read RIP s = word(pc + 204) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read R11 s = id /\ read R8 s = lhs /\ read R9 s = rhs /\
          ht_complete ctx nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_direct (HRefl x) db [] p))
     (MAYCHANGE [RIP;RSP;RAX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_REFL_RETURN = prove
 (ht_refl_return_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_complete] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let value w = vsubst [w,`w:int64`]
    `read (memory :> bytes32 (word_add cache (word(4 * val(w:int64))))) s` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`cache:int64`;
    `id:int64`;`lhs:int64`;`rhs:int64`;value `id:int64`;value `lhs:int64`;value `rhs:int64`]
    HT_REFL_FINISH) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "status"))) ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "status" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MATCH_MP_TAC HT_REFL_ALPHA THEN
  MAP_EVERY EXISTS_TAC [`l:term`;`r:term`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let ht_refl_rule_spec =
 `!pc stack ctx ra cells ends used tms db slots types nodes ws n nb tb mb names left x h p op.
    op = word 82 /\
    n < 2 EXP 64 /\ used < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types nodes) tms ws /\ LENGTH db = n /\ ht_slot tms left x ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_refl_mc /\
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
          ht_goal_graph nb tb mb names types nodes s /\ ht_complete ctx nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_direct (HRefl x) db h p))
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_REFL_RULE = prove
 (ht_refl_rule_spec,
  ht_one_equation_tac HT_REFL_ROUTE HT_REFL_SHAPE HT_REFL_REJECT HT_REFL_LOAD
    HT_REFL_EQUATION `pc+85` THEN
  let id = `word_ushr (read (memory :> bytes64 (word_add slots (word(8*left)))) s) 32` in
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`nodes:num->term->bool`;id;
    `read R8 y`;`read R9 y`;`x:term`;`l:term`;`r:term`;`p:term`;`db:(term list#term)list`]
    HT_REFL_RETURN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_goal_graph] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_goal_graph`)) THEN
  CONJ_TAC THEN MATCH_MP_TAC HT_DAG_WT THENL
   [MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`;`ts:int64 list`;`val(word_ushr
      (read (memory :> bytes64 (word_add slots (word(8*left)))) s) 32)`];
    MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`;`ts:int64 list`;`val(read R8 y)`]] THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_complete;READ_COMPONENT_COMPOSE;
    ARITH_RULE `(pc + 85) + 119 = pc + 204`]) THEN
  ASM_REWRITE_TAC[bytes_loaded;ht_complete;READ_COMPONENT_COMPOSE];
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_REFL_FINISH_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_claim_regs] THEN ASM_MESON_TAC[]]);;
