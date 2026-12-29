(* One recursive comparison over two pending children. *)
needs "../outer-proof/tframe.ml";;

let HT_TM_ENTER = prove
 (`!pc base wire tb nodes named types names p il w d x y lhs rhs. d < 393216 /\ (rhs ==> lhs) ==>
    ensures x86
     (\s. ht_tm_state pc base wire tb nodes named types names p il w d s /\
          ht_tm_push pc lhs rhs x y s)
     (\s. ht_tm_state pc base wire tb nodes named types names p il w (SUC d) s /\
          ht_tm_go pc (if rhs then 369 else 16) (ht_lo31 x) (ht_lo31 y) s /\
          read (memory :> bytes64 (ht_cell w d)) s =
             ht_pack (if lhs then 1 else 0) (val(ht_hi31 x)) (val(ht_hi31 y)))
     (ht_sm_keep w d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_tm_push;ht_tm_go] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_tm_state_tac `ht_tm_state pc base wire tb nodes named types names p il w d s` THEN
  let site = ASSUME `ht_tm_site pc base wire tb nodes named types names p il w s` in
  let depth = ASSUME `d < 393216` in
  HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`w:int64`;`d:num`;`x:int64`;`y:int64`;`lhs:bool`;`rhs:bool`] HT_TM_PUSH)
      (CONJ depth (CONJ (ASSUME `rhs ==> lhs`) (MATCH_MP HT_TM_ADDR (CONJ site depth))))) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    ASSUME_TAC(MATCH_MP HT_SM_PUSH_KEEP (CONJ depth h)))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  ht_tm_resume_tac `d:num` `d:num` `s:x86state`);;

let HT_TM_LEAVE = prove
 (`!pc base wire tb nodes named types names p il w d x y lhs. d < 393216 ==>
    ensures x86
     (\s. ht_tm_state pc base wire tb nodes named types names p il w (SUC d) s /\
          read RIP s = word(pc+556) /\
          read (memory :> bytes64 (ht_cell w d)) s =
             ht_pack (if lhs then 1 else 0) (val(ht_hi31 x)) (val(ht_hi31 y)))
     (\s. ht_tm_state pc base wire tb nodes named types names p il w d s /\
          ht_tm_go pc (if lhs then 369 else 16) (ht_hi31 x) (ht_hi31 y) s)
     (ht_sm_keep w d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_tm_push;ht_tm_go] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_tm_state_tac `ht_tm_state pc base wire tb nodes named types names p il w (SUC d) s` THEN
  MP_TAC(SPECL [`pc:num`;`w:int64`;`d:num`;`ht_hi31 x`;`ht_hi31 y`;`lhs:bool`] HT_TM_POP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_hi31;HT_LO31] THEN ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    ASSUME_TAC(SPECL [`w:int64`;`d:num`] (MATCH_MP HT_TM_POP_KEEP h)))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  ht_tm_resume_tac `SUC d` `d:num` `s:x86state`);;

let ht_tm_finish = new_definition
 `ht_tm_finish pc base wire tb nodes named types names p il w d ok s <=>
    read RIP s = word(pc+607) \/
    read RIP s = word(pc+556) /\ ht_tm_state pc base wire tb nodes named types names p il w d s /\
    ok`;;

let ht_tm_cmp = new_definition
 `ht_tm_cmp pc base wire tb nodes named types names p il w d pre ok <=>
    ensures x86
     (\s. ht_tm_state pc base wire tb nodes named types names p il w d s /\ pre s)
     (ht_tm_finish pc base wire tb nodes named types names p il w d ok)
     (ht_sm_keep w d)`;;

let ht_tm_pair_spec =
 `!pc base wire tb nodes named types names p il w d x y lhs rhs a b ok.
    d < 393216 /\ (rhs ==> lhs) /\
    ht_tm_cmp pc base wire tb nodes named types names p il w d
       (ht_tm_go pc (if lhs then 369 else 16) (ht_hi31 x) (ht_hi31 y)) a /\
    ht_tm_cmp pc base wire tb nodes named types names p il w (SUC d)
       (ht_tm_go pc (if rhs then 369 else 16) (ht_lo31 x) (ht_lo31 y)) b /\
    (a /\ b ==> ok)
    ==> ht_tm_cmp pc base wire tb nodes named types names p il w d (ht_tm_push pc lhs rhs x y) ok`;;

let HT_TM_PAIR = prove
 (ht_tm_pair_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tm_cmp] THEN
  GEN_REWRITE_TAC RAND_CONV [ensures] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "left") (CONJUNCTS_THEN2 (LABEL_TAC "right") ASSUME_TAC)))) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let enter = ht_tm_args @ [`d:num`;`x:int64`;`y:int64`;`lhs:bool`] in
  let depth = ASSUME `d < 393216` in
  HT_CHAIN_TAC(MATCH_MP (SPECL (enter @ [`rhs:bool`]) HT_TM_ENTER)
     (CONJ depth (ASSUME `rhs ==> lhs`))) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  REMOVE_THEN "right" HT_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `q:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out" o REWRITE_RULE[ht_tm_finish])
     (STRIP_ASSUME_TAC o MATCH_MP HT_SM_WEAK)) THEN
  let join u v z = ASSUME_TAC(MATCH_MP HT_SM_JOIN
     (CONJ (ASSUME (list_mk_comb(`ht_sm_keep`,[`w:int64`;`d:num`;u;v])))
           (ASSUME (list_mk_comb(`ht_sm_keep`,[`w:int64`;`d:num`;v;z]))))) in
  join `s:x86state` `t:x86state` `q:x86state` THEN
  REMOVE_THEN "out" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_tm_finish];ALL_TAC] THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL enter HT_TM_LEAVE) depth) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN
  join `s:x86state` `q:x86state` `z:x86state` THEN
  REMOVE_THEN "left" HT_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `e:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out" o REWRITE_RULE[ht_tm_finish]) ASSUME_TAC) THEN
  join `s:x86state` `z:x86state` `e:x86state` THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  REMOVE_THEN "out" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[ht_tm_finish] THEN
  ASM_MESON_TAC[]);;
