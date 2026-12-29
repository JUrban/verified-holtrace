(* The outer scan consumes the half-open interval of hypotheses and
   checks one tree at a time. The visit budget spans the whole list. *)
needs "../outer-proof/visit_tree.ml";;

let ht_visit_outer_frame = new_definition
 `ht_visit_outer_frame = MAYCHANGE [RIP;RAX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_VISIT_OPEN = prove
 (`!pc stack. ensures x86
     (\s. bytes_loaded s (word pc) ht_visit_mc /\ read RIP s = word pc /\ read RSP s = stack)
     (\s. read RIP s = word(pc+16) /\ read R14 s = word 0 /\
          read R15 s = word_sub stack (word 3145728))
     (MAYCHANGE [RIP;RBP;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_VISIT_EXEC (1--3) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_BLAST);;

let HT_VISIT_BACK = prove
 (`!pc. ensures x86
    (\s. bytes_loaded s (word pc) ht_visit_mc /\ read RIP s = word(pc+123) /\ read R14 s = word 0)
    (\s. read RIP s = word(pc+16))
    ht_visit_ro`,
  REWRITE_TAC[ht_visit_ro;SOME_FLAGS] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_VISIT_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_VISIT_NEXT = prove
 (`!pc slots p e i x. ensures x86
     (\s. bytes_loaded s (word pc) ht_visit_mc /\ read RIP s = word(pc+16) /\
          read R10 s = slots /\ read RSI s = p /\ read RCX s = e /\
          read (memory :> bytes64 p) s = i /\
          read (memory :> bytes64 (word_add slots (word(8 * val i)))) s = x)
     (\s. if e = p then read RIP s = word(pc+140)
          else read RIP s = word(pc+36) /\ read RSI s = word_add p (word 8) /\
               read RAX s = word_ushr x 32)
     ht_visit_outer_frame`,
  REWRITE_TAC[ht_visit_outer_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_VISIT_EXEC [1] THEN ht_visit_branch `e:int64 = p` 2 THENL
   [ALL_TAC;X86_STEPS_TAC HT_VISIT_EXEC (3--6)] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_VISIT_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_visit_mc /\ read RIP s = word(pc+137) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_merge_return`,
  REWRITE_TAC[ht_merge_return;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_VISIT_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_VISIT_OUTER = prove
 (`!s t. ht_visit_outer_frame s t ==> ht_visit_regs s t /\
         read memory t = read memory s /\ read R14 t = read R14 s`,
  REWRITE_TAC[ht_visit_outer_frame;ht_visit_regs;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_visit_list = new_recursive_definition list_RECURSION
 `(ht_visit_list nodes slots p e [] s <=> e = p) /\
  (ht_visit_list nodes slots p e (CONS h t) s <=>
     ~(e = p) /\ nodes (val(word_ushr (ht_flat_slot slots p (read memory s)) 32)) h /\
     ht_visit_list nodes slots (word_add p (word 8)) e t s)`;;

let ht_visit_loc = new_definition
 `ht_visit_loc pc base nodes work b slots p e hs s <=>
     ht_visit_state pc base nodes work b 0 s /\
     read R10 s = slots /\ read RSI s = p /\ read RCX s = e /\
     !t. ht_protected [(work,3145728)] s t ==> ht_visit_list nodes slots p e hs t`;;

let ht_visit_done = new_definition
 `ht_visit_done work s t <=> ht_visit_regs s t /\ ht_protected [(work,3145728)] s t`;;

let HT_VISIT_DONE = prove
 (`!work s t u. ht_visit_done work s t /\ ht_visit_done work t u ==> ht_visit_done work s u`,
  REWRITE_TAC[ht_visit_done;ht_visit_regs;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_VISIT_FOLLOW = prove
 (`!pc base nodes work b slots p e hs s t.
    ht_visit_loc pc base nodes work b slots p e hs s /\ ht_visit_done work s t /\
    read R14 t = word 0 /\ read RSI t = p ==>
    ht_visit_loc pc base nodes work b slots p e hs t`,
  REWRITE_TAC[ht_visit_loc;ht_visit_state;ht_visit_done;ht_visit_regs] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_VISIT_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN
    ASM_MESON_TAC[]]);;

let HT_VISIT_BYTES = prove
 (`!pc base nodes work b slots p e hs s. ht_visit_loc pc base nodes work b slots p e hs s ==>
     bytes_loaded s (word pc) ht_visit_mc /\ read R10 s = slots /\ read RSI s = p /\
     read RCX s = e /\ ht_visit_list nodes slots p e hs s`,
  REWRITE_TAC[ht_visit_loc;ht_visit_state] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM (ACCEPT_TAC o CONJUNCT1 o MATCH_MP HT_VISIT_SITE);
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ht_protected]]);;

let HT_VISIT_TAIL = prove
 (`!pc base nodes work b slots p e h hs s t.
    ht_visit_loc pc base nodes work b slots p e (CONS h hs) s /\
    ht_visit_outer_frame s t /\ read RSI t = word_add p (word 8)
    ==> ht_visit_loc pc base nodes work b slots (word_add p (word 8)) e hs t /\
        ht_visit_done work s t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_loc;ht_visit_state;ht_visit_list])
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP HT_VISIT_OUTER) ASSUME_TAC)) THEN
  SUBGOAL_THEN `ht_protected [(work,3145728)] s t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_visit_loc;ht_visit_state;ht_visit_done] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_regs] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_visit_regs`)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_VISIT_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[]]);;

let ht_visit_list_spec =
 `!pc base nodes work b v slots e. nodes (val b) v /\ (?x ty. v = Var x ty) ==>
    !hs p. ensures x86
     (\s. ht_visit_loc pc base nodes work b slots p e hs s /\ read RIP s = word(pc+16))
     (\s. read RIP s = word(pc+137) \/
          read RIP s = word(pc+140) /\ ALL (\t. ~VFREE_IN v t) hs)
     (ht_visit_done work)`;;

let HT_VISIT_LIST = prove
 (ht_visit_list_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    LABEL_TAC "tree" (REWRITE_RULE[ht_visit_contract]
       (MATCH_MP (SPECL [`pc:num`;`base:int64`;`nodes:num->term->bool`;
         `work:int64`;`b:int64`;`v:term`] HT_VISIT_TREE) th))) THEN
  let fetch =
    X_GEN_TAC `p:int64` THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_list] o MATCH_MP HT_VISIT_BYTES) THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`slots:int64`;`p:int64`;`e:int64`;
       `read (memory :> bytes64 p) s`;`ht_flat_slot slots p (read memory s)`] HT_VISIT_NEXT) THENL
     [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;ht_flat_slot];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC in
  LIST_INDUCT_TAC THENL
   [fetch THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_VISIT_OUTER) THEN
    ASM_REWRITE_TAC[ALL;ht_visit_done;ht_protected;READ_COMPONENT_COMPOSE];
    FIRST_X_ASSUM (LABEL_TAC "tail") THEN fetch] THEN
  let loc = ASSUME `ht_visit_loc pc base nodes work b slots p e (CONS h t) s` in
  let next = MATCH_MP HT_VISIT_TAIL (CONJ loc
     (CONJ (ASSUME `ht_visit_outer_frame s u`) (ASSUME `read RSI u = word_add p (word 8)`))) in
  STRIP_ASSUME_TAC next THEN ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_visit_loc] (CONJUNCT1 next))) THEN
  USE_THEN "tree" (MP_TAC o SPECL [`h:term`;`word_ushr (ht_flat_slot slots p (read memory s)) 32`;`0`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `y:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "result")
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_keep])) THEN
  SUBGOAL_THEN `ht_visit_done work s y` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_VISIT_DONE THEN EXISTS_TAC `u:x86state` THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[ht_visit_done];ALL_TAC] THEN
  REMOVE_THEN "result" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun th ->
    let st = REWRITE_RULE[ht_visit_state] th in
    if rand(concl th) <> `y:x86state` then failwith "y" else
    ASSUME_TAC(CONJUNCT1(MATCH_MP HT_VISIT_SITE (CONJUNCT1 st))) THEN
    ASSUME_TAC(el 3 (CONJUNCTS st))) THEN
  HT_CHAIN_TAC(SPEC `pc:num` HT_VISIT_BACK) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun h ->
    let rd,k = CONJ_PAIR(MATCH_MP HT_VISIT_RO h) in
    ASSUME_TAC rd THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_visit_keep] (SPECL [`work:int64`;`0`] k)))) THEN
  SUBGOAL_THEN `ht_visit_done work u z` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_VISIT_DONE THEN EXISTS_TAC `y:x86state` THEN ASM_REWRITE_TAC[ht_visit_done];ALL_TAC] THEN
  USE_THEN "tail" (HT_CHAIN_TAC o SPEC `word_add p (word 8):int64`) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VISIT_FOLLOW THEN EXISTS_TAC `u:x86state` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `q:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ALL] THEN MATCH_MP_TAC HT_VISIT_DONE THEN EXISTS_TAC `z:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VISIT_DONE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;
