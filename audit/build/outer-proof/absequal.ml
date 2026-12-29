(* The proposed and parent equations are decoded with the same
   destructor used by the binary rules. *)
needs "../outer-proof/absmatch.ml";;

let ht_absequal_mc = new_definition
 `ht_absequal_mc = APPEND ht_equation_mc (APPEND ht_holdclaim_mc
                     (APPEND ht_equation_mc ht_absmatch_mc))`;;

let HT_ABSEQUAL_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_absequal_mc <=>
           bytes_loaded s (word pc) ht_equation_mc /\
           bytes_loaded s (word(pc+119)) ht_holdclaim_mc /\
           bytes_loaded s (word(pc+128)) ht_equation_mc /\
           bytes_loaded s (word(pc+247)) ht_absmatch_mc`,
  REWRITE_TAC[ht_absequal_mc;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_HOLDCLAIM_EXEC;fst HT_EQUATION_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_absequal_spec =
 `!pc stack ctx ra nb tb mb names types nodes v left p b x z.
    ht_reference types nodes left x /\ ht_reference types nodes v b /\
    ht_reference types nodes p z ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_absequal_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read RDX s = mb /\
          read R11 s = x /\ read RCX s = word_ushr b 32 /\ read RAX s = z /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc + 299) /\ read RSP s = stack /\ read RDI s = ctx /\
          ht_abs_concludes v left p)
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_ABSEQUAL = prove
 (ht_absequal_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;HT_ABSEQUAL_BYTES;bytes_loaded;
     READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let run th = HT_CHAIN_TAC th THENL
    [ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE;GSYM ADD_ASSOC] THEN
     CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] in
  let read_eq off packed term st l r =
    MP_TAC(SPECL [off;`stack:int64`;`ra:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
       `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
       packed;term] HT_EQUATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN run] THEN
    X_GEN_TAC st THEN DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN l (X_CHOOSE_THEN r STRIP_ASSUME_TAC)))))))
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_EQ_HOLD)) THENL
     [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs];ALL_TAC] in
  let hold th frame st =
    run th THEN X_GEN_TAC st THEN DISCH_THEN(CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[GSYM ADD_ASSOC])
      (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP frame)) THEN
    SUBGOAL_THEN (subst[st,`w:x86state`] `ht_goal_graph nb tb mb names types nodes w`)
     ASSUME_TAC THENL [MATCH_MP_TAC HT_GOAL_GRAPH_MEMORY THEN EXISTS_TAC `s:x86state` THEN
                       ASM_REWRITE_TAC[];ALL_TAC] in
  read_eq `pc:num` `z:int64` `p:term` `s1:x86state` `l:term` `r:term` THEN
  hold (SPECL [`pc+119`;`x:int64`;`read R8 s1`;`read R9 s1`] HT_HOLDCLAIM)
    HT_HOLDCLAIM_FRAME `s2:x86state` THEN
  read_eq `pc+128` `x:int64` `left:term` `s3:x86state` `a:term` `c:term` THEN
  let read j = subst [j,`j:int64`] `read (memory :> bytes64 (ht_key_addr mb j)) s` in
  run (SPECL [`pc+247`;`stack:int64`;`ra:int64`;`mb:int64`;`word_ushr (b:int64) 32`;
     `read R8 s3`;`read R9 s3`;`read R8 s1`;`read R9 s1`;read `read R8 s1`;read `read R9 s1`]
     HT_ABSMATCH) THEN
  X_GEN_TAC `s4:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "matched")
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_ABSMATCH_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  REMOVE_THEN "matched" MP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `(pc+247)+52=pc+299`;ht_claim_regs] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  let hit a l i j =
    MP_TAC(SPECL [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`s:x86state`;`v:term`;a;l;
      `word_ushr (b:int64) 32`;i;j] HT_ABS_EXACT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_GOAL_ROOT THEN
      MAP_EVERY EXISTS_TAC [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
       `types:num->type->bool`;`s:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] in
  hit `a:term` `l:term` `read R8 s3` `read R8 s1` THEN
  DISCH_THEN(LABEL_TAC "lhs") THEN hit `c:term` `r:term` `read R9 s3` `read R9 s1` THEN
  REMOVE_THEN "lhs" MP_TAC THEN
  UNDISCH_TAC `ht_wt p` THEN UNDISCH_TAC `typeof p = Bool` THEN
  ASM_REWRITE_TAC[ht_abs_concludes] THEN MESON_TAC[term_INJ]);;
