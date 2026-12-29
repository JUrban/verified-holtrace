(* At each iteration R12 denotes the suffix that still needs a
   witness of occurrence. prop carries everything established so far. *)
needs "../../proof/acover_frame.ml";;

let ht_ac_flag = new_definition
 `ht_ac_flag prop s <=>
    read RAX s = word 0 \/ read RAX s = word 1 /\ prop`;;

let ht_ac_stop = new_definition
 `ht_ac_stop pc base prop s <=>
    read RIP s = word(pc+82) /\ read RSP s = word_add base (word 8) /\ ht_ac_flag prop s`;;

let ht_ac_scan = new_definition
 `ht_ac_scan pc base nb tb mb names types nodes tm len ra p vs <=>
    !i prop. types (val i) (ht_tyargs (MAP Tyvar vs)) /\ nodes (val tm) p ==>
    ensures x86
     (\s. ht_ac_live pc base nb tb mb names types nodes tm len ra s /\
          read RIP s = word(pc+54) /\ read RSP s = word_add base (word 8) /\
          read R12 s = i /\ ht_ac_flag prop s)
     (ht_ac_stop pc base (prop /\ ALL (\v. MEM v (ht_tmvars p)) vs))
     (ht_ac_frame base 3145736)`;;

let HT_AC_KEY = prove
 (`!nb tb mb names types nodes vs i s.
    ht_goal_graph nb tb mb names types nodes s /\ types (val i) (ht_tyargs (MAP Tyvar vs)) ==>
    ?w. read (memory :> bytes64 (ht_key_addr tb i)) s = w /\
        (ival w < &0 <=> ~(vs = [])) /\
        (!v rest. vs = CONS v rest ==>
         types (val(ht_hi31 w)) (Tyvar v) /\ types (val(ht_lo31 w)) (ht_tyargs (MAP Tyvar rest)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_KEYS) THEN
  EXISTS_TAC `read (memory :> bytes64 (ht_key_addr tb i)) s` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AC_SPINE THEN EXISTS_TAC `names:num->string->bool` THEN ASM_SIMP_TAC[]);;

let ht_ac_scan_tac vs =
  GEN_REWRITE_TAC I [ht_ac_scan] THEN REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_ac_facts `s:x86state` THEN
  UNDISCH_TAC `ht_ac_flag prop s` THEN REWRITE_TAC[ht_ac_flag] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_CHAIN_TAC(SPEC `pc:num` HT_AC_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o MATCH_MP (SPEC `base:int64` HT_AC_JUMP_FRAME))) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ac_stop;ht_ac_flag];
    ALL_TAC] THEN
  MP_TAC(SPECL (tl(tl ht_ac_params) @ [vs;`i:int64`;`s:x86state`]) HT_AC_KEY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[NOT_CONS_NIL;CONS_11] THEN STRIP_TAC];;

let HT_AC_EMPTY = prove
 (`!pc base nb tb mb names types nodes tm len ra p.
    ht_ac_scan pc base nb tb mb names types nodes tm len ra p []`,
  REPEAT GEN_TAC THEN ht_ac_scan_tac `[]:string list` THEN
  MP_TAC(SPECL [`pc:num`;`base:int64`;`tb:int64`;`i:int64`;`w:int64`] HT_AC_END) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_AC_CALL_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ac_stop;ht_ac_flag;ALL]);;

let ht_ac_step_spec =
 `!pc base nb tb mb names types nodes tm len ra p h vs.
    ht_ac_scan pc base nb tb mb names types nodes tm len ra p vs ==>
    ht_ac_scan pc base nb tb mb names types nodes tm len ra p (CONS h vs)`;;

let HT_AC_STEP = prove
 (ht_ac_step_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "prev" o REWRITE_RULE[ht_ac_scan]) THEN
  ht_ac_scan_tac `CONS (h:string) vs` THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[] o SPECL [`h:string`;`vs:string list`]) THEN
  MP_TAC(SPECL [`pc:num`;`base:int64`;`tb:int64`;`mb:int64`;`tm:int64`;`i:int64`;`w:int64`]
    HT_AC_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_AC_CALL_FRAME)) THEN
  ht_ac_restore `s:x86state` `t:x86state` THEN ht_ac_facts `t:x86state` THEN
  MP_TAC(SPECL (`pc+89`::tl ht_ac_params @ [`h:string`;`ht_hi31 w`;`tm:int64`;
    `p:term`;`word(pc+54):int64`]) HT_MENTION_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) (STRIP_ASSUME_TAC o MATCH_MP HT_AC_VISIT_FRAME)) THEN
  ht_ac_restore `t:x86state` `u:x86state` THEN
  REMOVE_THEN "prev" (MP_TAC o SPECL [`ht_lo31 w`;`MEM h (ht_tmvars p)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_ac_flag];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ALL] THEN
  MATCH_MP_TAC HT_AC_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AC_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_AC_SCAN = prove
 (`!pc base nb tb mb names types nodes tm len ra p vs.
    ht_ac_scan pc base nb tb mb names types nodes tm len ra p vs`,
  REPLICATE_TAC 12 GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[HT_AC_EMPTY;HT_AC_STEP]);;
