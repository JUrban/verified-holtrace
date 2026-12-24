(* The triple loader presents three typed slots to each conclusion check. *)
needs "../outer-proof/twice.ml";;

let ht_conclusion_check = new_definition
 `ht_conclusion_check code k <=>
   !pc stack ctx ra cache nb tb mb names types nodes m f g left right p x y z.
    ht_reference types nodes left x /\ ht_reference types nodes right y /\
    ht_reference types nodes p z /\ ht_encoded nodes cache m f g ==>
    ensures x86
     (\s. bytes_loaded s (word pc) code /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read memory s = m /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read RSI s = cache /\ read RDX s = mb /\
          read R11 s = x /\ read RCX s = y /\ read RAX s = z /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc + LENGTH code) /\ read RSP s = stack /\ read RDI s = ctx /\
          ht_concludes k left right p)
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let ht_triple_head_spec =
 `!code k. ht_conclusion_check code k ==> ht_binary_head (APPEND ht_triple_mc code) k`;;


let HT_TRIPLE_HEAD = prove
 (ht_triple_head_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_conclusion_check;ht_binary_head;ht_conclusion_slot;
     bytes_loaded_append;LENGTH_APPEND;fst HT_TRIPLE_EXEC;GSYM WORD_ADD;ht_queued] THEN
  DISCH_THEN(LABEL_TAC "body") THEN REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let addr v = subst[v,`v:num`] `ht_cell cells v` in
  let slot v = subst[addr v,`p:int64`] `read (bytes64 p) (m:int64->byte)`
  and packed v = subst[addr v,`p:int64`] `ht_flat_slot slots p m` in
  let vs = [`va:num`;`vb:num`;`v:num`] in
  MP_TAC(SPECL ([`pc:num`;`ctx:int64`;`slots:int64`;`cache:int64`;`cells:int64`;
    `ends:int64`;`mb:int64`;`i:num`;`j:num`;`n:num`] @ vs @ map slot vs @ map packed vs) HT_TRIPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE;ht_cell]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;ht_cell;ht_flat_slot] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_SETOPEN_FRAME o
     REWRITE_RULE[ht_triple_frame])) THEN
  REMOVE_THEN "body" (MP_TAC o SPECL ([`pc+92`;`stack:int64`;`ctx:int64`;`ra:int64`;
     `cache:int64`;`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
     `types:num->type->bool`;`nodes:num->term->bool`;`m:int64->byte`;`f:ht_local->int64`;
     `g:int64->ht_local`;`left:term`;`right:term`;`p:term`] @ map packed vs)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [SUBGOAL_THEN `ht_goal_graph nb tb mb names types nodes w` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_GOAL_GRAPH_MEMORY];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE;bytes_loaded]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;bytes_loaded] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ht_claim_regs;GSYM ADD_ASSOC] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs]);;

let ht_match_equation_mc = new_definition
 `ht_match_equation_mc = APPEND ht_equation_mc ht_twice_mc`;;

let ht_match_equation_spec =
 `!pc stack ctx ra cache nb tb mb names types nodes m f g left right p x y z.
    ht_reference types nodes left x /\ ht_reference types nodes right y /\
    ht_reference types nodes p z /\ ht_encoded nodes cache m f g ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_match_equation_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read memory s = m /\
          read RSI s = cache /\ read RDX s = mb /\
          read R11 s = x /\ read RCX s = y /\ read RAX s = z /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc + 149) /\ read RSP s = stack /\ read RDI s = ctx /\
          ht_wt p /\ typeof p = Bool /\
          ?l r. p = (l === r) /\ ht_localize left [] = ht_localize l [] /\
                ht_localize right [] = ht_localize r [])
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_MATCH_EQUATION = prove
 (ht_match_equation_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_match_equation_mc;bytes_loaded_append;
    GSYM WORD_ADD;fst HT_EQUATION_EXEC] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `z:int64`;`p:term`] HT_EQUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN STRIP_ASSUME_TAC)
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_EQUATION_KEEP)) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs];ALL_TAC] THEN
  MP_TAC(SPECL [`pc+119`;`stack:int64`;`ra:int64`;`cache:int64`;`x:int64`;`y:int64`;
    `read R8 u`;`read R9 u`;`nodes:num->term->bool`;`m:int64->byte`;
    `f:ht_local->int64`;`g:int64->ht_local`;`left:term`;`right:term`;`l:term`;`r:term`]
    HT_TWICE_ALPHA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_GOAL_ROOT];DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_TAC `bytes_loaded s (word(pc+119)) ht_twice_mc` THEN
    UNDISCH_TAC `read (memory :> bytes64 stack) s = ra` THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_TWICE_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_claim_regs;ARITH_RULE `(pc+119)+30 = pc+149`] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`l:term`;`r:term`] THEN ASM_REWRITE_TAC[]);;

let HT_MATCH_EQUATION_LENGTH = prove
 (`LENGTH ht_match_equation_mc = 149`,
  REWRITE_TAC[ht_match_equation_mc;LENGTH_APPEND;fst HT_EQUATION_EXEC;fst HT_TWICE_EXEC] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let ht_deduct_result_spec =
 `!left right p l r.
    ht_wt left /\ ht_wt p /\ typeof p = Bool /\
    p = (l === r) /\ ht_localize left [] = ht_localize l [] /\
    ht_localize right [] = ht_localize r []
    ==> ht_concludes 90 left right p`;;

let HT_DEDUCT_RESULT = prove
 (ht_deduct_result_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_concludes;ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  SUBGOAL_THEN `typeof l = typeof left` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[HT_WT;HT_LOCAL_ACONV]) THEN
    UNDISCH_TAC `welltyped p` THEN ASM_REWRITE_TAC[equation;WELLTYPED_CLAUSES] THEN ASM_MESON_TAC[ACONV_TYPE];
    ASM_REWRITE_TAC[HT_IMAGE_EQ]]);;

let HT_SLOT_WT = prove
 (`!nb tb mb names types nodes s t packed.
     ht_goal_graph nb tb mb names types nodes s /\ ht_reference types nodes t packed
     ==> ht_wt t`,
  REWRITE_TAC[ht_goal_graph;ht_reference;HT_WT] THEN MESON_TAC[HT_DAG_WT]);;

let ht_deduct_check_spec = `ht_conclusion_check ht_match_equation_mc 90`;;

let HT_DEDUCT_CHECK = prove
 (ht_deduct_check_spec,
  REWRITE_TAC[ht_conclusion_check;ensures;HT_MATCH_EQUATION_LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_MATCH_EQUATION) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  MATCH_MP_TAC HT_DEDUCT_RESULT THEN MAP_EVERY EXISTS_TAC [`l:term`;`r:term`] THEN
  ASM_MESON_TAC[HT_SLOT_WT]);;
