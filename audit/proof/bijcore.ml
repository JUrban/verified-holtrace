(* The body of both inverse laws. Only the two call return addresses
   and four saved words occupy scratch, with one return slot reused. *)
needs "../../proof/bijcore_app.ml";;

let ht_bc_frame = new_definition
 `ht_bc_frame stack s t <=>
    ht_claim_regs s t /\ ht_protected [(word_sub stack (word 40),40)] s t`;;

let HT_BC_TRANS = prove
 (`!stack s t u. ht_bc_frame stack s t /\ ht_bc_frame stack t u ==> ht_bc_frame stack s u`,
  REWRITE_TAC[ht_bc_frame;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_BC_RO = prove
 (`!stack s t. ht_dh_post s t ==> ht_bc_frame stack s t`,
  REWRITE_TAC[ht_bc_frame;ht_dh_post;ht_protected;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]);;

let HT_BC_PUSH = prove
 (`!stack s t. ht_bc_push stack s t \/ ht_bc_next stack s t ==>
    ht_bc_frame stack s t /\ read R8 t = read R8 s`,
  REWRITE_TAC[ht_bc_frame] THEN MESON_TAC[HT_BC_PUSH_FRAME]);;

let HT_BC_SAVED = prove
 (`!stack q w j p s t.
    ht_bc_saved stack q w j p s /\ ht_dh_post s t ==> ht_bc_saved stack q w j p t`,
  REWRITE_TAC ht_bc_ro THEN SIMP_TAC[]);;

let ht_bc_site = new_definition
 `ht_bc_site pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s <=>
    nonoverlapping (word pc,283) (word_sub stack (word 40),40) /\ read RBX s = ctx /\
    !t. ht_bc_frame stack s t ==>
        bytes_loaded t (word pc) ht_bijcore_mc /\ read (memory :> bytes64 stack) t = ra /\
        ht_ba_graph ctx nb tb mb names types nodes t /\
        ht_bc_row rs types q f ft t /\ ht_bc_row rs types w g gt t /\ ht_input t p xs`;;

let HT_BC_READ = prove
 (`!pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s t.
    ht_bc_site pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s /\
    ht_bc_frame stack s t ==>
    bytes_loaded t (word pc) ht_bijcore_mc /\ read RBX t = ctx /\
    read (memory :> bytes64 stack) t = ra /\ ht_ba_graph ctx nb tb mb names types nodes t /\
    ht_bc_row rs types q f ft t /\ ht_bc_row rs types w g gt t /\ ht_input t p xs`,
  REWRITE_TAC[ht_bc_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `t:x86state`) THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bc_frame;ht_claim_regs]) THEN ASM_SIMP_TAC[]);;

let ht_bijcore_spec =
 `!pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs var i j l r.
    nodes (val i) l /\ nodes (val j) r /\
    LENGTH xs = 1 /\ ht_symbol (MAP val (xs:byte list)) = SOME var ==>
    ensures x86
     (\s. ht_bc_site pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s /\
          read RIP s = word pc /\ read RSP s = stack /\ read R14 s = q /\ read R15 s = w /\
          read R8 s = i /\ read R9 s = j /\ read R11 s = p)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            l = Comb (Var (ht_const f) ft) (Comb (Var (ht_const g) gt) r) /\
            ?ty. r = Var (ht_user var) ty))
     (ht_bc_frame stack)`;;

let ht_bc_live st =
  MP_TAC(INST [st,`t:x86state`] (SPEC_ALL HT_BC_READ)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC];;

let ht_bc_after mid last =
  SUBGOAL_THEN (vsubst [last,`v:x86state`] `ht_bc_frame stack s v`) ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BC_TRANS THEN EXISTS_TAC mid THEN ASM_REWRITE_TAC[];
    ht_bc_live last];;

let ht_bc_peel second first mid last =
  let push = if second then HT_BC_NEXT else HT_BC_OPEN in
  MP_TAC(SPEC_ALL push) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC mid THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_BC_PUSH o
      (if second then DISJ2 `ht_bc_push stack u v` else C DISJ1 `ht_bc_next stack s t`))) THEN
  (if second then ht_bc_after first mid else ht_bc_live mid) THEN
  let args = if second then [`T`,`second:bool`;`g:string`,`name:string`;`gt:type`,`ty:type`;
     `read R8 u`,`i:int64`;`arg:term`,`tm:term`] else
    [`F`,`second:bool`;`f:string`,`name:string`;`ft:type`,`ty:type`;`l:term`,`tm:term`] in
  MP_TAC(REWRITE_RULE[] (INST args (SPEC_ALL HT_BC_PEEL))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC last THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (fun h -> ASSUME_TAC h THEN ASSUME_TAC (MATCH_MP (SPEC `stack:int64` HT_BC_RO) h))) THEN
  ht_bc_after mid last THEN
  MP_TAC(INST [mid,`s:x86state`;last,`t:x86state`] (SPEC_ALL HT_BC_SAVED)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN STRIP_TAC;;

let ht_bc_bad st =
  HT_CHAIN_TAC (SPEC_ALL HT_BC_REJECT) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_BC_RO) o MATCH_MP HT_BC_BRANCH_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BC_TRANS THEN EXISTS_TAC st THEN ASM_REWRITE_TAC[];;

let HT_BIJCORE_MACHINE = prove
 (ht_bijcore_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_bc_site]) THEN
  SUBGOAL_THEN `ht_bc_frame stack s s` ASSUME_TAC THENL
   [REWRITE_TAC[ht_bc_frame;ht_claim_regs;ht_protected];ht_bc_live `s:x86state`] THEN
  ht_bc_peel false `s:x86state` `t:x86state` `u:x86state` THENL [ht_bc_bad `u:x86state`;ALL_TAC] THEN
  ht_bc_peel true `u:x86state` `v:x86state` `y:x86state` THENL [ht_bc_bad `y:x86state`;ALL_TAC] THEN
  MP_TAC(INST [`read R8 y`,`id:int64`;`arg':term`,`x:term`] (SPEC_ALL HT_BC_END)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `b:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_BC_RO))) THEN
  ht_bc_after `y:x86state` `b:x86state` THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ht_bc_bad `b:x86state`;ALL_TAC;ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN ASM_REWRITE_TAC[]);;
