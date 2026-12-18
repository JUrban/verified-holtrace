(* The shared tail covers the empty-list shortcut, both inclusion
   directions, and all early exits, up to the caller's return address. *)
needs "../../proof/sclaim_checks.ml";;

let ht_sclaim_spec =
 `!pc stack ctx slots cache base masks nodes named types p il roots a b x y ra ls rs l r.
    ht_cv_list roots a x ls /\ ht_cv_list roots b y rs /\ roots x l /\ roots y r ==>
    ensures x86
     (\s. ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          ht_sl_regs a b x y s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
           ht_lreplace (ht_simage il) l = r /\
           set_of_list (MAP (ht_lreplace (ht_simage il)) ls) = set_of_list rs))
     (ht_sc_post stack 49232)`;;

let HT_SL_EMPTY = prove
 (`!ls roots a. ht_cv_list roots a a ls ==> ls = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_cv_list]);;

let HT_SL_SETS = prove
 (`!ls rs il.
     ALL (\l. EX (ht_sc_match (word 0) il l) rs) ls /\
     ALL (\r. EX (ht_sc_match (word 1) il r) ls) rs ==>
     set_of_list (MAP (ht_lreplace (ht_simage il)) ls) = set_of_list rs`,
  REWRITE_TAC[GSYM ALL_MEM;GSYM EX_MEM;ht_sc_match;EXTENSION;IN_SET_OF_LIST;MEM_MAP;
              WORD_REDUCE_CONV `word 1:int64 = word 0`] THEN MESON_TAC[]);;

let ht_sl_end before frame =
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    ASSUME_TAC(MATCH_MP HT_SC_JOIN (CONJ (ASSUME before) (frame h))))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];;

let ht_sl_bad before =
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_SL_BAD)
  THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_sl_end before (MATCH_MP (SPECL [`stack:int64`;`49232`] HT_SC_RET_POST));;

let HT_SCLAIM = prove
 (ht_sclaim_spec,
  let env = ASSUME ht_sl_env_tm in
  let st = `ht_sc_post stack 49232 s t`
  and su = `ht_sc_post stack 49232 s u`
  and sv = `ht_sc_post stack 49232 s v` in
  let xy = [`a:int64`;`b:int64`;`x:int64`;`y:int64`] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_SL_BYTES env) THEN
  HT_CHAIN_TAC(SPECL ([`pc:num`;`stack:int64`] @ xy) HT_SL_OPEN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ht_sl_here env o MATCH_MP (SPEC `stack:int64` HT_SL_RO))) THEN
  COND_CASES_TAC THENL
   [COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_sl_bad st];STRIP_TAC] THENL

   [MP_TAC(SPECL (ht_cv_args @ [`x:int64`;`y:int64`;`l:ht_local`;`r:ht_local`;`0`;`t:x86state`])
      HT_SL_COMPARE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0];REWRITE_TAC[WORD_SUB_0] THEN STRIP_TAC] THEN
    HT_CHAIN_TAC(SPECL (
      [`pc+120`;`stack:int64`] @ tl(tl ht_sc_site_args) @
      [`x:int64`;`y:int64`;`x:int64`;`y:int64`;`read R15 t`;`word 0:int64`;
       `ra:int64`;`l:ht_local`;`r:ht_local`]) HT_SCOMPARE) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[ht_sl_regs]) THEN ASM_REWRITE_TAC[ht_sc_cursors];ALL_TAC] THEN
    ht_sl_end st (fun h -> MATCH_MP HT_SL_GROW (CONJ (ARITH_RULE `49208 <= 49232`) h)) THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP HT_SL_EMPTY (REWRITE_RULE[ASSUME `a:int64 = x`] th))) THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP HT_SL_EMPTY (REWRITE_RULE[ASSUME `b:int64 = y`] th))) THEN
    ASM_REWRITE_TAC[MAP] THEN ASM_MESON_TAC[ht_sc_match];
    ALL_TAC] THEN
  MP_TAC(SPECL (ht_cv_args @ xy @ [`l:ht_local`;`r:ht_local`]) HT_SL_FIRST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_sl_next env (ASSUME st))) THENL [ht_sl_bad su;ALL_TAC] THEN
  MP_TAC(SPECL (ht_cv_args @ xy @ [`ls:ht_local list`;`rs:ht_local list`]) HT_SL_SECOND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_sl_next env (ASSUME su))) THENL [ht_sl_bad sv;ALL_TAC] THEN
  MP_TAC(SPECL (ht_cv_args @ [`v:x86state`;`0`]) HT_SL_COVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0];REWRITE_TAC[WORD_SUB_0] THEN DISCH_TAC] THEN
  MP_TAC(SPECL ([`pc+76`;`stack:int64`] @ tl(tl ht_cv_args) @
    [`b:int64`;`a:int64`;`y:int64`;`x:int64`;`a:int64`;`word 1:int64`;
     `ra:int64`;`rs:ht_local list`;`ls:ht_local list`]) HT_SCOVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_sl_end sv (fun h -> MATCH_MP HT_SL_GROW (CONJ (ARITH_RULE `49216 <= 49232`) h)) THEN
  DISJ2_TAC THEN MATCH_MP_TAC HT_SL_SETS THEN ASM_REWRITE_TAC[]);;
