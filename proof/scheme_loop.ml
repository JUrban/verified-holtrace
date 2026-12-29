(* The loop stops at one of two return blocks. At the positive exit
   there is a simultaneous substitution for the whole work list. *)
needs "../../proof/scheme_logic.ml";;
needs "../../proof/work_order.ml";;

let ht_poly_post = new_definition
 `ht_poly_post pc prop t <=>
    read RIP t = word(pc+291) \/ read RIP t = word(pc+294) /\ prop`;;

let ht_poly_done = new_definition
 `ht_poly_done pc stack tb names types fuel bound <=>
    !il pending. ensures x86
     (\s. ht_poly_state pc stack tb names types il pending s /\
          ht_scheme_work pending <= bound /\ read RBP s = fuel /\ read RIP s = word(pc+261))
     (ht_poly_post pc (ht_poly_sat il pending)) (ht_poly_keep stack)`;;

let ht_poly_pair = new_definition
 `ht_poly_pair pc stack tb names types fuel bound <=>
    !il pending a b l r. types (val a) l /\ types (val b) r ==>
    ensures x86
     (\s. ht_poly_state pc stack tb names types il pending s /\
          ht_scheme_work pending + ht_type_work l <= bound /\
          read RBP s = fuel /\ ht_poly_go pc 27 a b s)
     (ht_poly_post pc (ht_poly_sat il (APPEND pending [(r,l)]))) (ht_poly_keep stack)`;;

let HT_POLY_LIFT = prove
 (`!pc stack s t u p q.
    ht_poly_post pc p u /\ ht_poly_keep stack t u /\ ht_poly_keep stack s t /\ (p ==> q)
    ==> eventually x86 (\v. ht_poly_post pc q v /\ ht_poly_keep stack s v) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_poly_post] THEN DISCH_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_MESON_TAC[HT_POLY_JOIN]);;

let ht_poly_params =
 [`pc:num`;`stack:int64`;`tb:int64`;`names:num->string->bool`;`types:num->type->bool`];;

let ht_poly_lists = [`il:(type#type)list`;`pending:(type#type)list`];;

let ht_poly_facts il pending st =
  let h = REWRITE_RULE[ht_poly_state] (ASSUME
   (list_mk_comb(`ht_poly_state`,ht_poly_params @ [il;pending;st]))) in
  let site = CONJUNCT1 h in
  STRIP_ASSUME_TAC h THEN STRIP_ASSUME_TAC (MATCH_MP HT_POLY_READ site) THEN
  MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS(REWRITE_RULE[ht_poly_site] site)));;

let ht_poly_start =
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_poly_facts (hd ht_poly_lists) (last ht_poly_lists) `s:x86state`;;

let ht_poly_lift from =
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    let prop = rand(rator(concl th)) in
    MATCH_MP_TAC HT_POLY_LIFT THEN MAP_EVERY EXISTS_TAC [from;prop] THEN ASSUME_TAC th)
     ASSUME_TAC) THEN ASM_REWRITE_TAC[];;

let ht_poly_static s t =
  SUBGOAL_THEN (list_mk_comb(`ht_poly_keep`,[`stack:int64`;s;t])) ASSUME_TAC THENL
    [MATCH_MP_TAC HT_POLY_STATIC THEN ASM_REWRITE_TAC[];ALL_TAC];;

let ht_poly_bad =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_poly_post];;

let ht_poly_done_spec =
 `!pc stack tb names types fuel bound.
    ht_poly_pair pc stack tb names types fuel bound ==> ht_poly_done pc stack tb names types fuel bound`;;

let HT_POLY_DONE = prove
 (ht_poly_done_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_poly_pair;ht_poly_done] THEN DISCH_THEN(LABEL_TAC "pair") THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `pending:(type#type)list` HT_POLY_LAST) THENL
   [REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    ht_poly_facts (hd ht_poly_lists) `[]:(type#type)list` `s:x86state` THEN
    HT_CHAIN_TAC(SPEC `pc:num` HT_POLY_END) THENL [ASM_REWRITE_TAC[LENGTH];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> ASSUME_TAC(SPEC `stack:int64` (MATCH_MP HT_POLY_SAVED (MATCH_MP HT_POLY_SAVE th))))) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_poly_post;ht_poly_sat;ALL] THEN
    DISJ2_TAC THEN EXISTS_TAC `[]:(type#type)list` THEN REWRITE_TAC[ALL];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_poly_facts (hd ht_poly_lists) `APPEND (rest:(type#type)list) [(y,x)]` `s:x86state` THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_POLY_SNOC;HT_SCHEME_WORK_APPEND;ht_scheme_work;LENGTH_APPEND;LENGTH;
     ADD_CLAUSES;FST;SND]) THEN
  let i = `read (bytes64 (ht_cell (ht_visit_area stack) (LENGTH (rest:(type#type)list)))) (read memory s)` in
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(rest:(type#type)list)`;i] HT_POLY_POP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_POLY_POP_KEEP)) THEN ht_poly_static `s:x86state` `t:x86state` THEN
  REMOVE_THEN "pair" (MP_TAC o SPECL [`il:(type#type)list`;`rest:(type#type)list`;
      mk_comb(mk_comb(`word_ushr:int64->num->int64`,i),`31`);mk_comb(`ht_lo31`,i);`x:type`;`y:type`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_poly_state] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_POLY_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ASM_ARITH_TAC];
    ht_poly_lift `t:x86state`]);;
