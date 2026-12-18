(* The successful postcondition retains the slices and both slots for
   freshness, symbol installation and the subsequent bijection claims. *)
needs "../../proof/ajoin_params.ml";;

let ht_aj_known_result = new_definition
 `ht_aj_known_result stack ra layout prior old policy ds tys tms db a bs buf k s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ read RAX s = word 1 /\
     ?u j ty p name absn repn vs i zs.
       ht_aj_fact policy ds tys tms db bs u j ty p name absn repn vs /\
       i + LENGTH zs <= LENGTH bs /\ 3 + LENGTH vs <= k /\
       ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s /\
       read R14 s = word u /\ read RBP s = word j /\ read R12 s = word(LENGTH vs) /\ read R13 s = buf /\
       ht_known (ht_add_graph prior (val(read R11 s)) (ht_tyargs (MAP Tyvar vs)))
                old layout tys tms s)`;;

let ht_ajoin_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k prior old.
    ht_aj_gate region names live scratch pc stack a bs tbl ctx layout cells ends room limit
      policy ds tys tms db buf arr k ==>
    ensures x86
     (\s. ht_aj_entry pc stack ra arr a bs tbl ctx buf k (LENGTH tys) (LENGTH tms) (LENGTH db) s /\
          ht_known prior old layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s)
     (\s. ht_aj_known_result stack ra layout prior old policy ds tys tms db a bs buf k s /\
          ht_proof_store (FST layout) cells ends room limit tms db s)
     (ht_aj_frame layout stack buf arr k)`;;

let ht_aj_live t =
  MP_TAC(INST [t,`t:x86state`] (SPEC_ALL HT_AJ_LIVE)) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC];;

let ht_aj_end t =
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_RETURN_KEEP) THEN
  SUBGOAL_THEN `ht_aj_frame layout stack buf arr k s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AJ_TRANS THEN EXISTS_TAC t THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_AJ_RETURN_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN (vsubst [mk_icomb(`FST:A#B->A`,ht_chn_layout),`ctx:int64`]
    `ht_proof_store ctx cells ends room limit tms db v`) ASSUME_TAC THENL
   [MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
     [vsubst [mk_icomb(`FST:A#B->A`,ht_chn_layout),`ctx:int64`]
       `ht_proof_regions ctx cells ends room limit`;
      `ht_aj_writes layout stack buf arr k`;`s:x86state`] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aj_frame]) THEN
    ASM_REWRITE_TAC[HT_STORE_FOOTPRINT];ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_aj_known_result];;

let HT_AJOIN_MACHINE = prove
 (ht_ajoin_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aj_gate]) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_AJ_START) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aj_entry]) THEN
  ht_aj_live `t:x86state` THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_DECODE) THENL
   [HT_CHAIN_TAC(SPEC_ALL HT_AJ_FAIL) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ht_aj_end `t:x86state`;ALL_TAC] THEN
  MP_TAC(SPEC_ALL HT_AJ_PARAMS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_aj_frame]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_aj_frame layout stack buf arr k s w` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AJ_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_aj_live `w:x86state` THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ht_pa_result;
     WORD_RULE `word_add (word_sub (x:int64) y) y = x`]
     (check (fun th -> fst(strip_comb(concl th)) = `ht_pa_result`) h)))) THEN
  HT_CHAIN_TAC(SPEC_ALL HT_AJ_RETURN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_aj_end `w:x86state` THEN FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:num`;`j:num`;`ty:type`;`p:term`;`name:string`;`absn:string`;
    `repn:string`;`vs:string list`;`i:num`;`zs:byte list`] THEN
  ht_aj_rows `w:x86state` `v:x86state` THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_aj_fields]) THEN ASM_REWRITE_TAC[ht_aj_fact;ht_aj_fields] THEN
  MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `w:x86state` THEN ASM_REWRITE_TAC[]);;
