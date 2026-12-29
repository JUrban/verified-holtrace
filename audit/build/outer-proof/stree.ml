(* Structural induction is on the source. The candidate may have any
   shape, including an arbitrary compound image of a single variable. *)
needs "../outer-proof/srun.ml";;

let ht_sm_contract = new_definition
 `ht_sm_contract pc base masks nodes named types p il w l <=>
    !a b r d. nodes (val a) l /\ nodes (val b) r /\ d <= 393216 ==>
    ensures x86
     (\s. ht_sm_state pc base masks nodes named types p il w d s /\
          read RIP s = word(pc+16) /\ read R9 s = a /\ read R10 s = b)
     (ht_sm_finish pc base masks nodes named types p il w l r d)
     (ht_sm_keep w d)`;;

let ht_sm_pair_spec =
 `!pc base masks nodes named types p il w d x y u v m n.
    ht_sm_contract pc base masks nodes named types p il w u /\
    ht_sm_contract pc base masks nodes named types p il w v /\
    nodes (val(ht_hi31 x)) u /\ nodes (val(ht_lo31 x)) v /\
    nodes (val(ht_hi31 y)) m /\ nodes (val(ht_lo31 y)) n /\ d < 393216 ==>
    ensures x86
     (\s. ht_sm_state pc base masks nodes named types p il w d s /\
          read RIP s = word(pc+144) /\
          read R9 s = x /\ read R10 s = y /\ read R11 s = x /\ read RAX s = y)
     (ht_sm_finish pc base masks nodes named types p il w (HApp u v) (HApp m n) d)
     (ht_sm_keep w d)`;;

let HT_SM_PAIR = prove
 (ht_sm_pair_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_contract] THEN
  GEN_REWRITE_TAC RAND_CONV [ensures] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "left")
    (CONJUNCTS_THEN2 (LABEL_TAC "right") STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let enter = ht_sm_args @ [`d:num`;`x:int64`;`y:int64`] in
  let depth = ASSUME `d < 393216` in
  HT_CHAIN_TAC(MATCH_MP (SPECL enter HT_SM_ENTER) depth) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  USE_THEN "right" (fun th -> MP_TAC(SPECL [`ht_lo31 x`;`ht_lo31 y`;`n:ht_local`;`SUC d`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
    [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `q:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out" o REWRITE_RULE[ht_sm_finish])
     (STRIP_ASSUME_TAC o MATCH_MP HT_SM_WEAK)) THEN
  let join u v z = ASSUME_TAC(MATCH_MP HT_SM_JOIN
     (CONJ (ASSUME (list_mk_comb(`ht_sm_keep`,[`w:int64`;`d:num`;u;v])))
           (ASSUME (list_mk_comb(`ht_sm_keep`,[`w:int64`;`d:num`;v;z]))))) in
  join `s:x86state` `t:x86state` `q:x86state` THEN
  REMOVE_THEN "out" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_sm_finish];ALL_TAC] THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL enter HT_SM_LEAVE) depth) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN
  join `s:x86state` `q:x86state` `z:x86state` THEN
  USE_THEN "left" (fun th -> MP_TAC(SPECL [`ht_hi31 x`;`ht_hi31 y`;`m:ht_local`;`d:num`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `e:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out" o REWRITE_RULE[ht_sm_finish]) ASSUME_TAC) THEN
  join `s:x86state` `z:x86state` `e:x86state` THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  REMOVE_THEN "out" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[ht_sm_finish;ht_lreplace]);;

let ht_sm_induction_spec =
 `!pc base masks nodes named types p il w l.
    (!u v. l = HApp u v ==>
       ht_sm_contract pc base masks nodes named types p il w u /\
       ht_sm_contract pc base masks nodes named types p il w v) /\
    (!ty u. l = HLam ty u ==> ht_sm_contract pc base masks nodes named types p il w u)
    ==> ht_sm_contract pc base masks nodes named types p il w l`;;

let HT_SM_INDUCTION = prove
 (ht_sm_induction_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "app") (LABEL_TAC "lam")) THEN
  GEN_REWRITE_TAC I [ht_sm_contract] THEN
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [ensures] THEN BETA_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_sm_args @ [`a:int64`;`b:int64`;`l:ht_local`;`r:ht_local`;`d:num`]) HT_SM_ONCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_sm_case] THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_sm_finish];
    MP_TAC(SPECL (ht_sm_args @ [`d:num`;`read R9 t`;`read R10 t`;`l:ht_local`;`r:ht_local`]) HT_SM_EQUAL);
    MP_TAC(SPECL (ht_sm_args @ [`d:num`;`read R9 t`;`read R10 t`;`v:term`;`r:ht_local`]) HT_SM_LEAF);
    REMOVE_THEN "lam" (fun ih ->
      FIRST_ASSUM(fun h ->
        MP_TAC(SPECL [`read R9 t`;`read R10 t`;`v:ht_local`;`d:num`]
          (REWRITE_RULE[ht_sm_contract] (MP (SPECL [`ty:type`;`u:ht_local`] ih) h)))));
    REMOVE_THEN "app" (fun ih -> FIRST_ASSUM(STRIP_ASSUME_TAC o MP (SPECL [`u:ht_local`;`v:ht_local`] ih))) THEN
    MP_TAC(SPECL (ht_sm_args @ [`d:num`;`read R9 t`;`read R10 t`;
      `u:ht_local`;`v:ht_local`;`m:ht_local`;`n:ht_local`]) HT_SM_PAIR)] THEN
  ((ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[];ALL_TAC]) THEN
   X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "child") ASSUME_TAC) THEN
   MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
    [REMOVE_THEN "child" MP_TAC THEN ASM_REWRITE_TAC[ht_sm_finish;ht_lreplace;ht_local_INJ];
     MATCH_MP_TAC HT_SM_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]));;

let HT_SM_TREE = prove
 (`!pc base masks nodes named types p il w l.
     ht_sm_contract pc base masks nodes named types p il w l`,
  MAP_EVERY X_GEN_TAC ht_sm_args THEN MATCH_MP_TAC ht_local_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THEN
  MATCH_MP_TAC HT_SM_INDUCTION THEN REWRITE_TAC[ht_local_INJ;ht_local_DISTINCT] THEN
  ASM_MESON_TAC[]);;
