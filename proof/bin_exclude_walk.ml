(* The work list is read from the top. Only the candidate half of a
   marked frame contributes to the exclusion test. *)
needs "../../proof/bin_exclude_context.ml";;

let ht_ex_get s =
  ht_mt_reg `ht_ex_context` (fun th ->
    let all = CONJUNCTS(REWRITE_RULE[ht_ex_context] th) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 6 all)) THEN
    STRIP_ASSUME_TAC (MATCH_MP (SPEC s (el 6 all)) (ASSUME (mk_comb(rand(concl th),s)))));;

let HT_EX_HEAD = prove
 (`!pc stack nodes base work v bits live g var K.
    ht_ex_context pc stack nodes base work v bits live g var K ==>
    !path s a goal. live (ht_seek_low a) /\ K s /\
    ht_alpha_path base path s /\ LENGTH path <= 134217728 /\
    read RIP s = word(pc+28) /\ read R8 s = word_zx a /\
    read R10 s = base /\ read R11 s = ht_alpha_pos(LENGTH path) /\
    (!t. K t /\ read RIP t = word(pc+69) ==> eventually x86 goal t) /\
    (!t. K t /\ ht_alpha_path base path t /\
         read RIP t = word(pc+9) /\ read R10 t = base /\ read R11 t = ht_alpha_pos(LENGTH path) /\
         (!x b. var x b = ht_seek_low a ==> ~ht_seek_free (g v) x b)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_ex_get `s:x86state` THEN
  MP_TAC (INST [`ht_seek_low a`,`i:int32`] (SPEC_ALL HT_EX_READ)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN `f:int64` STRIP_ASSUME_TAC)] THEN
  HT_BIN_CHAIN_TAC (SPEC_ALL HT_EX_LOOKUP) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP(SPECL [`stack:int64`;`work:int64`] HT_EX_LOOKUP_FRAME))) THEN
  HT_BIN_HAVE HT_EX_CONTINUE THEN ht_ex_get `u:x86state` THEN
  MP_TAC (SPECL ([`pc:num`;`stack:int64`;`nodes:int64`;`work:int64`;`base:int64`;ht_alpha_depth;
     `ht_seek_low a`;`f:int64`;`v:int32`] @ ht_cp_graph) HT_EX_SEARCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "result") ASSUME_TAC) THEN
  HT_BIN_HAVE HT_EX_CONTINUE THEN REMOVE_THEN "result" STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_EX_CLEAR THEN
    MAP_EVERY EXISTS_TAC [`bits:string->ht_plain_type->num`;`live:int32->bool`;`f:int64`] THEN
    ASM_SIMP_TAC[]]);;

let HT_EX_WALK = prove
 (`!pc stack nodes base work v bits live g var K.
    ht_ex_context pc stack nodes base work v bits live g var K ==>
    !path s goal. ht_ex_live live path /\ K s /\
    ht_alpha_path base path s /\ LENGTH path <= 134217728 /\
    read RIP s = word(pc+9) /\ read R10 s = base /\ read R11 s = ht_alpha_pos(LENGTH path) /\
    (!t. K t /\ read RIP t = word(pc+69) ==> eventually x86 goal t) /\
    (!t. K t /\ read RIP t = word(pc+72) /\ ht_ex_safe var path (g v)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH;HT_ALPHA_POS;ht_ex_safe;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ht_ex_get `s:x86state` THEN HT_BIN_CHAIN_TAC (SPEC_ALL HT_EX_EMPTY) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o MATCH_MP(SPECL [`stack:int64`;`work:int64`] HT_EX_EMPTY_FRAME))) THEN
    ASM_MESON_TAC[ht_ex_context];ALL_TAC] THEN
  X_GEN_TAC `h:int32#int32#int64` THEN X_GEN_TAC (mk_var("path",ht_alpha_list)) THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  REWRITE_TAC[ht_alpha_path;LENGTH;HT_ALPHA_POS;ht_ex_live;ht_ex_safe;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_ex_get `s:x86state` THEN
  SUBGOAL_THEN `LENGTH(path:(int32#int32#int64)list) <= 134217728` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`base:int64`;ht_alpha_depth;`FST(SND(h:int32#int32#int64))`] HT_EX_STEP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HT_ALPHA_DEPTH];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (STRIP_ASSUME_TAC o MATCH_MP(SPECL [`stack:int64`;`work:int64`] HT_EX_STEP_FRAME))) THEN
  HT_BIN_HAVE HT_EX_CONTINUE THEN
  ASM_CASES_TAC `bit 31 (FST(SND(h:int32#int32#int64)))` THENL
   [FIRST_ASSUM (fun th -> MATCH_MP_TAC (SPECL [mk_var("path",ht_alpha_list);`u:x86state`;
      `FST(SND(h:int32#int32#int64))`;`goal:x86state->bool`] (MATCH_MP HT_EX_HEAD th))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    REMOVE_THEN "ih" (MATCH_MP_TAC o SPECL [`t:x86state`;`goal:x86state->bool`]);
    REMOVE_THEN "ih" (MATCH_MP_TAC o SPECL [`u:x86state`;`goal:x86state->bool`])] THEN
  ASM_REWRITE_TAC[ht_ex_live;ht_ex_safe] THEN GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
