(* Reject a name equal to that of any remaining descriptor. *)
needs "../../proof/manifest_rows.ml";;

let ht_mf_later_spec =
 `!rows pc p a xs. LENGTH rows < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 /\ ~(xs = []) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\
          read RIP s = word(pc+66) /\ read R10 s = p /\ read R11 s = word(LENGTH rows) /\
          read RAX s = a /\ read RBP s = word(LENGTH xs) /\ ht_input s a xs /\ ht_mf_rows p rows s)
     (\s. read RIP s = word(pc+102) \/ read RIP s = word(pc+14) /\ ~MEM xs (MAP SND rows))
     ht_mf_outer`;;

let HT_MF_LATER = prove
 (ht_mf_later_spec,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;LENGTH;MAP;MEM;SND] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    HT_CHAIN_TAC(SPEC `pc:num` HT_MF_AGAIN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ht_mf_preserve o MATCH_MP HT_MF_MORE_KEEP)) THEN
    ht_mf_pass;ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:int64`;`ys:byte list`;`rows:(int64#byte list)list`] THEN
  DISCH_THEN(LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN REWRITE_TAC[ht_mf_rows;FST;SND] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`p:int64`;`LENGTH(rows:(int64#byte list)list)`;`a:int64`;`b:int64`;
                `xs:byte list`;`ys:byte list`] HT_MF_LINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_mf_preserve) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_mf_pass;ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`p:int64`;`LENGTH(rows:(int64#byte list)list)`] HT_MF_NEXT) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_mf_preserve o MATCH_MP HT_MF_MORE_KEEP)) THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`pc:num`;`word_add p (word 48):int64`;`a:int64`;`xs:byte list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [MP_TAC(SPECL [`u:x86state`;`s:x86state`;`word_add p (word 48):int64`;`rows:(int64#byte list)list`] HT_MF_ROWS_KEEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN SUBST1_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;
    X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_mf_preserve) THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ht_mf_pass]);;
