(* A failed trial advances the inner cursor. A successful trial
   advances the outer cursor and provides a substitution witness. *)
needs "../../proof/scover_site.ml";;

let ht_cv_try_spec =
 `!pc stack ctx slots cache base masks nodes named types p il roots a b x y start rev l r.
    roots a l /\ roots b r ==>
    ensures x86
     (\s. ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots s /\
          read RIP s = word(pc+13) /\ read RSP s = stack /\ ht_sc_cursors a b x y start rev s)
     (\s. read RSP s = stack /\
          (read RIP s = word(pc+8) /\ ht_sc_cursors a (word_add b (word 8)) x y start rev s \/
           read RIP s = word pc /\ ht_sc_cursors (word_add a (word 8)) b x y start rev s /\
           ht_sc_match rev il l r))
     (ht_sc_post stack 49216)`;;

let ht_cv_advance h post =
  let env = MATCH_MP HT_CV_KEEP (CONJ h post) in
  ASSUME_TAC post THEN ASSUME_TAC env THEN ASSUME_TAC(MATCH_MP HT_CV_BYTES env);;

let ht_cv_read_keep h env =
  let a,b,c = match CONJUNCTS (MATCH_MP HT_CV_RO h) with
    | [a;b;c] -> a,b,c | _ -> failwith "cover" in
  ASSUME_TAC c THEN ht_cv_advance env
    (MATCH_MP (SPECL [`stack:int64`;`49216`] HT_SC_RO) (CONJ a b));;

let HT_CV_TRY = prove
 (ht_cv_try_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let env = ASSUME ht_cv_env_tm in
  ASSUME_TAC(MATCH_MP HT_CV_BYTES env) THEN
  ASSUME_TAC(hd(CONJUNCTS(REWRITE_RULE[ht_cv_env;ht_cv_place;ht_sc_area] env))) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`] HT_CV_CALL) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    let post,regs = CONJ_PAIR(MATCH_MP HT_CV_CALL_KEEP h) in
    ht_cv_advance env post THEN STRIP_ASSUME_TAC regs)) THEN
  let after = ASSUME (vsubst [`u:x86state`,`s:x86state`] ht_cv_env_tm) in
  ASSUME_TAC(CONJUNCT2(REWRITE_RULE[ht_cv_env] after)) THEN
  MP_TAC(SPECL (ht_cv_args @ [`a:int64`;`b:int64`;`l:ht_local`;`r:ht_local`;`u:x86state`]) HT_CV_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  HT_CHAIN_TAC(SPECL ([`pc+44`;`word_sub stack (word 8):int64`] @ tl(tl ht_sc_site_args) @
    [`a:int64`;`b:int64`;`x:int64`;`y:int64`;`start:int64`;`rev:int64`;`word(pc+18):int64`;
     `l:ht_local`;`r:ht_local`]) HT_SCOMPARE) THENL
   [UNDISCH_TAC `ht_sc_cursors a b x y start rev s` THEN
    ASM_REWRITE_TAC[ht_sc_cursors] THEN MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (LABEL_TAC "result" o REWRITE_RULE ht_sc_adjust) (fun post ->
     ht_cv_advance env (MATCH_MP HT_SC_JOIN (CONJ (ASSUME `ht_sc_post stack 49216 s u`)
      (MATCH_MP (SPECL [`stack:int64`;`49216`;`8`;`49208`] HT_SC_GROW)
        (CONJ (ARITH_RULE `8+49208 <= 49216`) post)))))) THEN
  REMOVE_THEN "result" (fun th ->
    let h = CONJUNCTS th in MAP_EVERY ASSUME_TAC h) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`;`x:int64`;`y:int64`;`start:int64`;
    `rev:int64`;`read RAX t`] HT_CV_TEST) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun h ->
    ht_cv_read_keep h (ASSUME (vsubst [`t:x86state`,`s:x86state`] ht_cv_env_tm)))) THEN
  COND_CASES_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN
  TRY (MATCH_MP_TAC HT_SC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];MATCH_MP_TAC HT_SC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let ht_cv_seek_spec =
 `!rs pc stack ctx slots cache base masks nodes named types p il roots a b x y start rev l.
    roots a l /\ ht_cv_list roots b y rs ==>
    ensures x86
     (\s. ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots s /\
          read RIP s = word(pc+8) /\ read RSP s = stack /\ ht_sc_cursors a b x y start rev s)
     (\s. read RSP s = stack /\
          ((read RIP s = word(pc+35) /\ ht_sc_cursors a y x y start rev s) \/
           (read RIP s = word pc /\ EX (ht_sc_match rev il l) rs /\
            ?b'. ht_sc_cursors (word_add a (word 8)) b' x y start rev s)))
     (ht_sc_post stack 49216)`;;

let HT_CV_SEARCH = prove
 (ht_cv_seek_spec,
  let env = ASSUME ht_cv_env_tm in
  let body =
    REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_cv_list;EX] THEN STRIP_TAC THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ASSUME_TAC(MATCH_MP HT_CV_BYTES env) THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`;`x:int64`;`y:int64`;
       `start:int64`;`rev:int64`] HT_CV_SEEK) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (fun h -> ht_cv_read_keep h env)) in
  LIST_INDUCT_TAC THENL
   [body THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    UNDISCH_THEN `b:int64 = y` SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN body] THEN
  let init = [`a:int64`;`b:int64`;`x:int64`;`y:int64`;`start:int64`;`rev:int64`] in
  let push = ASSUME `ht_sc_post stack 49216 s u` in
  MP_TAC(SPECL (ht_cv_args @ init @ [`l:ht_local`;`h:ht_local`]) HT_CV_TRY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (fun post -> ht_cv_advance env (MATCH_MP HT_SC_JOIN (CONJ push post)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `b:int64` THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "ih" (fun ih -> MP_TAC(SPECL (ht_cv_args @
    [`a:int64`;`word_add b (word 8):int64`;`x:int64`;`y:int64`;`start:int64`;
     `rev:int64`;`l:ht_local`]) ih)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (fun post -> ASSUME_TAC(MATCH_MP HT_SC_JOIN (CONJ
       (ASSUME `ht_sc_post stack 49216 s v`) post)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `b':int64` THEN ASM_REWRITE_TAC[]);;
