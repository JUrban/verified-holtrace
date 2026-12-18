(* The leading character is checked separately from the nonempty suffix.
   Both checks refer to the same interned name. *)
needs "../../proof/defhead_name.ml";;

let HT_DH_IDENTITY = prove
 (`!names w full k c xs name.
    ht_namekey names w full /\ word_zx w:byte = word_zx (k:int64) /\
    word_zx k:byte = word(ht_ascii c) /\
    MAP val (xs:byte list) = ht_text name /\ ~(name = "") ==>
    ?tail. ht_suffix names (val(word_ushr w 8)) tail /\
       (MAP val xs = ht_text tail ==> full = CONS c name /\ names (val(word_ushr w 8)) name)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DH_UNPACK) THEN
  EXISTS_TAC `cs:string` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ht_ascii c' = ht_ascii c` MP_TAC THENL
   [SUBGOAL_THEN `(word(ht_ascii c'):byte) = word(ht_ascii c)` MP_TAC THENL
     [ASM_MESON_TAC[];SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_8;ARITH_RULE `2 EXP 8 = 256`;
       MOD_LT;HT_ASCII_BOUND]];
    RULE_ASSUM_TAC (REWRITE_RULE[ht_suffix]) THEN ASM_MESON_TAC[HT_CHAR;HT_TEXT]]);;

let ht_dh_var_spec =
 `!pc nb tb mb names types nodes p xs name c k i l.
    LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text name /\ ~(name = "") /\
    word_zx k:byte = word(ht_ascii c) /\ nodes (val i) l ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_defhead_mc /\ read RIP s = word pc /\
          read R8 s = i /\ read RDX s = mb /\ read RDI s = nb /\ read RSI s = p /\
          read R11 s = k /\ read RCX s = word(LENGTH xs) /\ ht_input s p xs /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. read RIP s = word(pc+92) \/ read RIP s = word(pc+100) /\
          names (val(read R14 s)) name /\
          ?ty. l = Var (CONS c name) ty /\ types (val(read RBP s)) ty)
     ht_dh_base`;;

let HT_DH_VAR = prove
 (ht_dh_var_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_DH_NAMES) THEN
  let x = `read (memory :> bytes64 (ht_key_addr mb i)) s` in
  let id = `word_ushr (read (memory :> bytes64 (ht_key_addr mb i)) s) 31` in
  let w = `read (memory :> bytes64 (ht_key_addr nb
               (word_ushr (read (memory :> bytes64 (ht_key_addr mb i)) s) 31))) s` in
  SUBGOAL_THEN `ht_key names types nodes (read (memory :> bytes64 (ht_key_addr mb i)) s) l` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_VIEW_KEY THEN MAP_EVERY EXISTS_TAC
      [`nb:int64`;`tb:int64`;`mb:int64`;`s:x86state`;`i:int64`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`mb:int64`;`i:int64`;x] HT_DH_TAG) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ht_dh_preserve o MATCH_MP HT_DH_TAG_KEEP)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_dh_pass] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g ->
    STRIP_ASSUME_TAC(MATCH_MP HT_KEY_VAR (CONJ h g)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g ->
    ASSUME_TAC (MP (SPECL [id;`x:string`] (REWRITE_RULE[ht_dh_names] h)) g))) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`nb:int64`;x;w;`k:int64`] HT_DH_PREFIX) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ht_dh_preserve o MATCH_MP HT_DH_PREFIX_KEEP)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_dh_pass] THEN
  MP_TAC(SPECL [`names:num->string->bool`;w;`x:string`;`k:int64`;`c:char`;`xs:byte list`;`name:string`]
     HT_DH_IDENTITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN `tail:string` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`xs:byte list`;`pc:num`;`nb:int64`;`names:num->string->bool`;`p:int64`;
    list_mk_comb(`word_ushr:int64->num->int64`,[w;`8`]);`tail:string`] HT_DH_NAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [(let mem = ht_dh_names::ht_mf_mem in RULE_ASSUM_TAC(REWRITE_RULE mem) THEN ASM_REWRITE_TAC mem);ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_dh_preserve) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_dh_pass;ALL_TAC] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g -> STRIP_ASSUME_TAC (MP h g))) THEN
  ht_dh_pass THEN DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN ASM_REWRITE_TAC[]);;
