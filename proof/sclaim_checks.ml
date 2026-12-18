(* In the nonempty case the conclusion is checked first and then
   inclusion from the parent to the claim. The reverse scan is last. *)
needs "../../proof/sclaim_site.ml";;

let ht_sl_first_spec =
 `!pc stack ctx slots cache base masks nodes named types p il roots a b x y l r.
    roots x l /\ roots y r ==>
    ensures x86
     (\s. ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots s /\
          read RIP s = word(pc+14) /\ read RSP s = stack /\ ht_sl_regs a b x y s /\ read RBP s = word 0)
     (\s. read RSP s = stack /\
          (read RIP s = word(pc+73) \/
           read RIP s = word(pc+37) /\ ht_sc_cursors a y x y b (word 0) s /\
           ht_lreplace (ht_simage il) l = r))
     (ht_sc_post stack 49232)`;;

let ht_sl_second_spec =
 `!pc stack ctx slots cache base masks nodes named types p il roots a b x y ls rs.
    ht_cv_list roots a x ls /\ ht_cv_list roots b y rs ==>
    ensures x86
     (\s. ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots s /\
          read RIP s = word(pc+37) /\ read RSP s = stack /\ ht_sc_cursors a y x y b (word 0) s)
     (\s. read RSP s = stack /\
          (read RIP s = word(pc+73) \/
           read RIP s = word(pc+76) /\ ht_sc_cursors b a y x a (word 1) s /\
           ALL (\l. EX (ht_sc_match (word 0) il l) rs) ls))
     (ht_sc_post stack 49232)`;;

let ht_sl_begin th =
  let env = ASSUME ht_sl_env_tm in
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_SL_BYTES env) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`a:int64`;`b:int64`;`x:int64`;`y:int64`] th) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (ht_sl_here env o MATCH_MP HT_SL_PUSH));;

let ht_sl_nest bound =
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE ht_sc_adjust th))) (fun post ->
    let outer,cell = CONJ_PAIR(MATCH_MP HT_SL_NEST (CONJ bound post)) in
    ASSUME_TAC cell THEN ht_sl_next (ASSUME ht_sl_env_tm)
      (ASSUME `ht_sc_post stack 49232 s u`) outer));;

let ht_sl_back th =
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`a:int64`;`b:int64`;`x:int64`;`y:int64`;`read RAX v`] th)
  THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun h ->
    ASSUME_TAC(MATCH_MP HT_SC_JOIN (CONJ (ASSUME `ht_sc_post stack 49232 s v`)
      (MATCH_MP (SPEC `stack:int64` HT_SL_RO) h))))) THEN
  COND_CASES_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_sc_match];;

let HT_SL_FIRST = prove
 (ht_sl_first_spec,
  ht_sl_begin HT_SL_CONCLUSION THEN
  MP_TAC(SPECL (ht_cv_args @ [`x:int64`;`y:int64`;`l:ht_local`;`r:ht_local`;`16`;`u:x86state`])
      HT_SL_COMPARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL];STRIP_TAC] THEN
  HT_CHAIN_TAC(SPECL ([`pc+120`;`word_sub stack (word 16):int64`] @ tl(tl ht_sc_site_args) @
    [`x:int64`;`y:int64`;`x:int64`;`y:int64`;`b:int64`;`word 0:int64`;`word(pc+30):int64`;
     `l:ht_local`;`r:ht_local`]) HT_SCOMPARE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_sl_nest (ARITH_RULE `49208 <= 49216`) THEN ht_sl_back HT_SL_BACK);;

let HT_SL_SECOND = prove
 (ht_sl_second_spec,
  ht_sl_begin HT_SL_SUBSET THEN
  MP_TAC(SPECL (ht_cv_args @ [`u:x86state`;`16`]) HT_SL_COVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL];DISCH_TAC] THEN
  MP_TAC(SPECL ([`pc+76`;`word_sub stack (word 16):int64`] @ tl(tl ht_cv_args) @
    [`a:int64`;`y:int64`;`x:int64`;`y:int64`;`b:int64`;`word 0:int64`;
     `word(pc+44):int64`;`ls:ht_local list`;`rs:ht_local list`]) HT_SCOVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_sl_nest (ARITH_RULE `49216 <= 49216`) THEN ht_sl_back HT_SL_SWAP);;
