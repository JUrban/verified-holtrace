(* The empty work list has its own continuation, which verifies that
   there are no trailing tokens. A live list has its head in registers. *)
needs "../outer-proof/expect_stack.ml";;

let ht_ex_ready = new_recursive_definition list_RECURSION
 `(ht_ex_ready pc ctx stack ptr n [] s <=>
    read RIP s = word(pc+295) /\ ht_ex_cursor ctx stack ptr n 0 s) /\
  (ht_ex_ready pc ctx stack ptr n (CONS h ps) s <=>
    read RIP s = word(pc+34) /\ read RDX s = word(FST h) /\ read RAX s = SND h /\
    ht_ex_cursor ctx stack ptr n (LENGTH ps) s /\ ht_ex_stack (ht_visit_area stack) ps s)`;;

let ht_ex_move = new_definition
 `ht_ex_move pc ctx stack ptr n kids ps <=>
    !s. bytes_loaded s (word pc) ht_expect_mc /\
        ht_ex_cursor ctx stack ptr n (LENGTH ps) s /\
        ht_ex_stack (ht_visit_area stack) ps s /\ ht_ex_action pc kids s ==>
        eventually x86
         (\t. ht_protected [(ht_visit_area stack,3145728)] s t /\
              read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
              read RSP t = stack /\
              (read RIP t = word(pc+306) \/
               (LENGTH (APPEND kids ps) <= 393217 /\
                ht_ex_ready pc ctx stack ptr n (APPEND kids ps) t))) s`;;

let HT_EX_DONE = prove
 (`!pc ctx stack ptr n. ht_ex_move pc ctx stack ptr n [] []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_move;ht_ex_action;ht_ex_cursor;ht_ex_ready;ht_ex_stack;
    APPEND;LENGTH] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC (REWRITE_RULE[ARITH] (SPECL [`pc:num`;`0`] HT_EX_LEAVE)) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ex_branch] o MATCH_MP HT_EX_BRANCH)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE;ARITH]);;

let ht_ex_more_move_spec =
 `!pc ctx stack ptr n d i ps.
    SUC (LENGTH ps) <= 393216 /\ ht_ex_fits (d,i) ==>
    ht_ex_move pc ctx stack ptr n [] (CONS (d,i) ps)`;;

let HT_EX_MORE_MOVE = prove
 (ht_ex_more_move_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_fits;FST;SND;ht_ex_move;ht_ex_cursor;ht_ex_action;
    ht_ex_ready;APPEND;LENGTH;ht_ex_stack] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`SUC(LENGTH(ps:(num#int64)list))`] HT_EX_LEAVE) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN DISCH_THEN HT_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ex_branch] o MATCH_MP HT_EX_BRANCH)) THEN
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(ps:(num#int64)list)`;
     `d:num`;`i:int64`] HT_EX_POP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_EX_POP_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN DISJ2_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;MATCH_MP_TAC HT_EX_STACK_MEM THEN EXISTS_TAC `s:x86state` THEN
    ASM_REWRITE_TAC[]]);;

let HT_EX_SINGLE = prove
 (`!pc ctx stack ptr n h ps. LENGTH ps <= 393216 ==> ht_ex_move pc ctx stack ptr n [h] ps`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_move;ht_ex_cursor;ht_ex_action;ht_ex_ready;
    APPEND;LENGTH;HD;TL;NOT_CONS_NIL] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC (SPEC `pc:num` HT_EX_AGAIN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ex_branch] o MATCH_MP HT_EX_BRANCH)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN DISJ2_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;MATCH_MP_TAC HT_EX_STACK_MEM THEN EXISTS_TAC `s:x86state` THEN
    ASM_REWRITE_TAC[]]);;

let ht_ex_double_spec =
 `!pc ctx stack ptr n h j ps. LENGTH ps <= 393216 /\
    nonoverlapping (word pc,316) (ht_visit_area stack,3145728)
    ==> ht_ex_move pc ctx stack ptr n [h;j] ps`;;

let HT_EX_CELL = prove
 (`!pc w d. nonoverlapping (word pc,316) (w,3145728) /\ d < 393216 ==>
    nonoverlapping (word pc,316) (ht_cell w d,8)`,
  REWRITE_TAC[ht_cell] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_EX_DOUBLE = prove
 (ht_ex_double_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_move;ht_ex_cursor;ht_ex_action;ht_ex_ready;
    APPEND;LENGTH;HD;TL;NOT_CONS_NIL;ht_ex_stack] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let len = `LENGTH(ps:(num#int64)list)` in
  MP_TAC(SPECL [`pc:num`;len] HT_EX_ROOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN HT_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "branch")
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ex_branch] o MATCH_MP HT_EX_BRANCH)) THEN
  ASM_CASES_TAC `LENGTH(ps:(num#int64)list) < 393216` THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]] THEN
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;len;`FST(j:num#int64)`;`SND(j:num#int64)`] HT_EX_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EX_CELL THEN ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_EX_PUSH_KEEP
      (CONJ (ASSUME `LENGTH(ps:(num#int64)list) < 393216`) h)))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[PAIR]) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ht_protected [(ht_visit_area stack,3145728)] u t` THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  DISJ2_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC HT_EX_STACK_KEEP THEN EXISTS_TAC `u:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EX_STACK_MEM THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[]);;

let HT_EX_MOVE = prove
 (`!pc ctx stack ptr n kids ps. LENGTH ps <= 393216 /\ ALL ht_ex_fits ps /\
    nonoverlapping (word pc,316) (ht_visit_area stack,3145728)
    ==> ht_ex_move pc ctx stack ptr n kids ps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let split xs h t =
    DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN h (X_CHOOSE_THEN t SUBST_ALL_TAC))
       (ISPEC xs list_CASES) in
  split `kids:(num#int64)list` `h:num#int64` `k:(num#int64)list` THENL
   [split `ps:(num#int64)list` `p:num#int64` `rest:(num#int64)list` THENL
     [REWRITE_TAC[HT_EX_DONE];ALL_TAC] THEN
    MP_TAC (ISPEC `p:num#int64` (cases "prod")) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `i:int64` SUBST_ALL_TAC)) THEN
    MATCH_MP_TAC HT_EX_MORE_MOVE THEN RULE_ASSUM_TAC (REWRITE_RULE[ALL;LENGTH]) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    split `k:(num#int64)list` `j:num#int64` `tail:(num#int64)list` THENL
     [MATCH_MP_TAC HT_EX_SINGLE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_CASES_TAC `tail:(num#int64)list = []` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EX_DOUBLE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ht_ex_move;ht_ex_action;NOT_CONS_NIL;HD;TL]]]);;
