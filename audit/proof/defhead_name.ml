(* Relate raw bytes to interned name suffixes. *)
needs "../../proof/defhead_step.ml";;

let ht_dh_names = new_definition
 `ht_dh_names nb names s <=>
    !i name. names (val i) name ==>
     ht_namekey names (read (memory :> bytes64 (ht_key_addr nb i)) s) name`;;

let HT_DH_NAMES = prove
 (`!nb tb mb names types nodes s. ht_goal_graph nb tb mb names types nodes s ==>
       ht_dh_names nb names s`,
  REWRITE_TAC[ht_goal_graph;ht_dh_names] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_GRAPH_FETCH THEN
  MAP_EVERY EXISTS_TAC [`ns:int64 list`;`i:int64`;`nb:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let HT_DH_UNPACK = prove
 (`!names w name. ht_namekey names w name ==>
      ?c cs. name = CONS c cs /\ ht_suffix names (val(word_ushr w 8)) cs /\
             word_zx w:byte = word(ht_ascii c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_namekey] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:char`;`cs:string`] THEN
  ASM_SIMP_TAC[HT_EX_CHAR;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 64`]);;

let HT_DH_OCTET = prove
 (`!c b. word(ht_ascii c):byte = b ==> val b = ht_ascii c`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[VAL_WORD;DIMINDEX_8;MOD_LT;ARITH_RULE `2 EXP 8 = 256`;HT_ASCII_BOUND]);;

let ht_dh_frames = [ht_dh_saved;ht_dh_base;ht_claim_regs];;

let ht_dh_preserve h = ASSUME_TAC h THEN STRIP_ASSUME_TAC(REWRITE_RULE ht_dh_frames h);;

let ht_dh_pass =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC ht_dh_frames;;

let ht_dh_name_spec =
 `!xs pc nb names p i name.
    LENGTH xs < 2 EXP 64 /\ ht_suffix names (val i) name ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_defhead_mc /\ read RIP s = word(pc+55) /\
          read RCX s = word(LENGTH xs) /\ read RAX s = i /\ read RDI s = nb /\ read RSI s = p /\
          ht_dh_names nb names s /\ ht_input s p xs)
     (\s. read RIP s = word(pc+92) \/ read RIP s = word(pc+100) /\ MAP val xs = ht_text name)
     ht_dh_saved`;;

let HT_DH_NAME = prove
 (ht_dh_name_spec,
  LIST_INDUCT_TAC THENL [ALL_TAC;FIRST_X_ASSUM (LABEL_TAC "ih")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH;HT_INPUT_CONS] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`i:int64`] HT_DH_END) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ht_dh_preserve o MATCH_MP HT_DH_SCAN)) THEN
    ASM_CASES_TAC `i:int64 = word 0` THEN ht_dh_pass THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_suffix;ASSUME `i:int64 = word 0`;VAL_WORD_0]) THEN
    ASM_REWRITE_TAC[ht_text;MAP];ALL_TAC] THEN
  ASM_CASES_TAC `i:int64 = word 0` THENL
   [MP_TAC(SPECL [`pc:num`;`LENGTH(t:byte list)`] HT_DH_SHORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ht_dh_preserve o MATCH_MP HT_DH_SCAN)) THEN
    ht_dh_pass;ALL_TAC] THEN
  let w = `read (memory :> bytes64 (ht_key_addr nb i)) s` in
  SUBGOAL_THEN `ht_namekey names (read (memory :> bytes64 (ht_key_addr nb i)) s) name` MP_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_dh_names;ht_suffix;VAL_EQ_0]) THEN ASM_MESON_TAC[];
    DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP HT_DH_UNPACK)] THEN
  MP_TAC(SPECL [`pc:num`;`nb:int64`;`i:int64`;`p:int64`;`LENGTH(t:byte list)`;w;`h:byte`] HT_DH_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (ht_dh_preserve o MATCH_MP HT_DH_SCAN)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_dh_pass] THEN
  SUBGOAL_THEN `val(h:byte) = ht_ascii c` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_DH_OCTET THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`pc:num`;`nb:int64`;`names:num->string->bool`;
      `word_add p (word 1):int64`;`word_ushr (read (memory :> bytes64 (ht_key_addr nb i)) s) 8`;`cs:string`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [(let mem = ht_dh_names::ht_mf_mem in RULE_ASSUM_TAC (REWRITE_RULE mem) THEN ASM_REWRITE_TAC mem);
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_dh_preserve) THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ht_dh_pass THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ht_text]) THEN ASM_REWRITE_TAC[ht_text;MAP]]);;
