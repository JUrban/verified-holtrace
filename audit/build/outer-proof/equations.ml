(* Load and destruct three equations for TRANS and MK_COMB. *)
needs "../outer-proof/eqmp.ml";;

let ht_holdclaim_mc = define_assert_from_elf "ht_holdclaim_mc" "../holdclaim.o"
 ([0x4d;0x89;0xc6;0x4d;0x89;0xcf;0x4c;0x89;0xd8]);;

let HT_HOLDCLAIM_EXEC = X86_MK_EXEC_RULE ht_holdclaim_mc;;
(* Keep the first parent's sides across the second parent decode. *)


let ht_holdleft_mc = define_assert_from_elf "ht_holdleft_mc" "../holdleft.o"
 ([0x4c;0x89;0xc5;0x4d;0x89;0xcb;0x48;0x89;0xc8]);;

let HT_HOLDLEFT_EXEC = X86_MK_EXEC_RULE ht_holdleft_mc;;

let ht_equations_mc = new_definition
 `ht_equations_mc = APPEND ht_equation_mc (APPEND ht_holdclaim_mc
       (APPEND ht_equation_mc (APPEND ht_holdleft_mc ht_equation_mc)))`;;

let HT_EQUATIONS_LENGTH = prove
 (`LENGTH ht_equations_mc = 375`,
  REWRITE_TAC[ht_equations_mc;LENGTH_APPEND;fst HT_HOLDCLAIM_EXEC;fst HT_HOLDLEFT_EXEC;
    fst HT_EQUATION_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_EQUATIONS_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_equations_mc <=>
           bytes_loaded s (word pc) ht_equation_mc /\
           bytes_loaded s (word(pc+119)) ht_holdclaim_mc /\
           bytes_loaded s (word(pc+128)) ht_equation_mc /\
           bytes_loaded s (word(pc+247)) ht_holdleft_mc /\
           bytes_loaded s (word(pc+256)) ht_equation_mc`,
  REWRITE_TAC[ht_equations_mc;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_HOLDCLAIM_EXEC;fst HT_HOLDLEFT_EXEC;fst HT_EQUATION_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_HOLDCLAIM = prove
 (`!pc x l r. ensures x86
     (\s. bytes_loaded s (word pc) ht_holdclaim_mc /\ read RIP s = word pc /\
          read R11 s = x /\ read R8 s = l /\ read R9 s = r)
     (\s. read RIP s = word(pc+9) /\ read RAX s = x /\ read R14 s = l /\ read R15 s = r)
     (MAYCHANGE [RIP;RAX;R14;R15])`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_HOLDCLAIM_EXEC [1;2;3] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_HOLDLEFT = prove
 (`!pc y a b. ensures x86
     (\s. bytes_loaded s (word pc) ht_holdleft_mc /\ read RIP s = word pc /\
          read RCX s = y /\ read R8 s = a /\ read R9 s = b)
     (\s. read RIP s = word(pc+9) /\ read RAX s = y /\ read RBP s = a /\ read R11 s = b)
     (MAYCHANGE [RIP;RAX;RBP;R11])`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_HOLDLEFT_EXEC [1;2;3] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_EQ_HOLD = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX;R8;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read R11 t = read R11 s /\ read RDI t = read RDI s /\ read RDX t = read RDX s /\
        read RCX t = read RCX s /\ read RSI t = read RSI s /\ read RBP t = read RBP s /\
        read R14 t = read R14 s /\ read R15 t = read R15 s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_HOLDCLAIM_FRAME = prove
 (`!s t. MAYCHANGE [RIP;RAX;R14;R15] s t ==>
    read memory t = read memory s /\ ht_claim_regs s t /\ read RSP t = read RSP s /\
    read RDI t = read RDI s /\ read RDX t = read RDX s /\ read RSI t = read RSI s /\
    read RCX t = read RCX s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_HOLDLEFT_FRAME = prove
 (`!s t. MAYCHANGE [RIP;RAX;RBP;R11] s t ==>
    read memory t = read memory s /\ ht_claim_regs s t /\ read RSP t = read RSP s /\
    read RDI t = read RDI s /\ read RDX t = read RDX s /\ read RSI t = read RSI s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_sides = new_definition
 `ht_sides nodes left right p a b c d l r s <=>
    left = (a === b) /\ right = (c === d) /\ p = (l === r) /\
    nodes (val(read RBP s)) a /\ nodes (val(read R11 s)) b /\
    nodes (val(read R8 s)) c /\ nodes (val(read R9 s)) d /\
    nodes (val(read R14 s)) l /\ nodes (val(read R15 s)) r`;;

let ht_equations_spec =
 `!pc stack ctx ra cache nb tb mb names types nodes left right p x y z.
    ht_reference types nodes left x /\ ht_reference types nodes right y /\
    ht_reference types nodes p z ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_equations_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read RSI s = cache /\ read RDX s = mb /\
          read R11 s = x /\ read RCX s = y /\ read RAX s = z /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc + 375) /\ read RSP s = stack /\ read RDI s = ctx /\
          read RSI s = cache /\ read RDX s = mb /\ ht_wt p /\ typeof p = Bool /\
          ht_wt left /\ ht_wt right /\
          ?a b c d l r. ht_sides nodes left right p a b c d l r s)
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_EQUATIONS = prove
 (ht_equations_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;HT_EQUATIONS_BYTES;bytes_loaded;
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
  read_eq `pc+128` `x:int64` `left:term` `s3:x86state` `a:term` `b:term` THEN
  hold (SPECL [`pc+247`;`y:int64`;`read R8 s3`;`read R9 s3`] HT_HOLDLEFT)
    HT_HOLDLEFT_FRAME `s4:x86state` THEN
  read_eq `pc+256` `y:int64` `right:term` `s5:x86state` `c:term` `d:term` THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_claim_regs;ARITH_RULE `(pc+256)+119=pc+375`] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`a:term`;`b:term`;`c:term`;`d:term`;`l:term`;`r:term`] THEN
  ASM_REWRITE_TAC[ht_sides]);;

let ht_sides_check = new_definition
 `ht_sides_check code k <=>
   !pc stack ctx ra cache nb tb mb names types nodes m f g left right p a b c d l r.
    ht_encoded nodes cache m f g /\ ht_wt p /\ typeof p = Bool /\
    ht_wt left /\ ht_wt right ==>
    ensures x86
     (\s. bytes_loaded s (word pc) code /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read memory s = m /\ read RSI s = cache /\ read RDX s = mb /\
          ht_sides nodes left right p a b c d l r s /\ ht_goal_graph nb tb mb names types nodes s)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc + LENGTH code) /\ read RSP s = stack /\ read RDI s = ctx /\
          ht_concludes k left right p)
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let ht_equations_check_spec =
 `!code k. ht_sides_check code k ==> ht_conclusion_check (APPEND ht_equations_mc code) k`;;

let HT_EQUATIONS_CHECK = prove
 (ht_equations_check_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sides_check;ht_conclusion_check;LENGTH_APPEND;
    bytes_loaded_append;GSYM WORD_ADD;HT_EQUATIONS_LENGTH] THEN
  DISCH_THEN(LABEL_TAC "body") THEN REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN MP_TAC(SPEC_ALL HT_EQUATIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN STRIP_ASSUME_TAC)
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs])) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs];ALL_TAC] THEN
  REMOVE_THEN "body" (MP_TAC o SPECL [`pc+375`;`stack:int64`;`ctx:int64`;`ra:int64`;
    `cache:int64`;`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;`m:int64->byte`;`f:ht_local->int64`;
    `g:int64->ht_local`;`left:term`;`right:term`;`p:term`;`a:term`;`b:term`;`c:term`;
    `d:term`;`l:term`;`r:term`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [SUBGOAL_THEN `ht_goal_graph nb tb mb names types nodes w` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_GOAL_GRAPH_MEMORY];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE;bytes_loaded]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;bytes_loaded] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ht_claim_regs;GSYM ADD_ASSOC] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs]);;
