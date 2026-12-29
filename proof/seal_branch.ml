(* Transition from a leaf to its type, with the additional live-binder
   check only for a variable whose name is in the user namespace. *)
needs "../../proof/seal_checks.ml";;

let ht_seal_args = ht_seal_params @ [`fuel:int64`;`bound:num`] @ ht_seal_lists;;

let ht_seal_work_tac =
  let work = [ht_jobs_work;ht_job_work;ht_term_work;ht_type_work] in
  RULE_ASSUM_TAC (REWRITE_RULE work) THEN REWRITE_TAC work THEN ASM_ARITH_TAC;;

let ht_seal_atom_spec =
 `!pc stack nb tb mb names types nodes fuel bound marks todo x ty.
    ht_seal_visit pc stack nb tb mb names types nodes fuel bound /\
    ht_jobs_work (CONS (HCover ty) todo) <= bound /\
    types (val (ht_lo31 x)) ty ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+258) /\ read R10 s = x)
     (ht_seal_post pc (ht_seal_ok marks (CONS (HCover ty) todo)))
     (ht_poly_keep stack)`;;

let HT_SEAL_ATOM = prove
 (ht_seal_atom_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "visit" o REWRITE_RULE[ht_seal_visit])
      STRIP_ASSUME_TAC) THEN ht_seal_start THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`x:int64`] HT_SEAL_LEAF) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_seal_ro_step `s:x86state` `t:x86state` THEN
  REMOVE_THEN "visit" (MP_TAC o SPECL (ht_seal_lists @
    [`word 1:int64`;`ht_lo31 x`;`HCover ty`])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_seal_ref];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ht_seal_lift `t:x86state`]);;

let ht_seal_var_spec =
 `!pc stack nb tb mb names types nodes fuel bound marks todo i x v ty.
    ht_seal_visit pc stack nb tb mb names types nodes fuel bound /\
    ht_jobs_work (CONS (HCover ty) todo) <= bound /\
    nodes (val i) (Var v ty) /\ names (val(word_ushr x 31)) v /\ types (val(ht_lo31 x)) ty ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+205) /\ read R8 s = i /\ read R10 s = x)
     (ht_seal_post pc (ht_seal_ok marks (CONS (HInspect (Var v ty)) todo)))
     (ht_poly_keep stack)`;;

let HT_SEAL_VAR = prove
 (ht_seal_var_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_seal_start THEN
  MP_TAC(SPECL (ht_seal_params @ [`fuel:int64`] @ ht_seal_lists @
    [`i:int64`;`x:int64`;`v:string`;`ty:type`]) HT_SEAL_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ht_seal_ro_after `s:x86state` `t:x86state` THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_seal_bad;ALL_TAC] THEN
  MP_TAC(SPECL (ht_seal_args @ [`x:int64`;`ty:type`]) HT_SEAL_ATOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ht_seal_lift `t:x86state` THEN ASM_REWRITE_TAC[HT_SEAL_TERMS]]);;

let ht_seal_dispatch th =
  FIRST_ASSUM (fun h -> if lhand(concl h) = `val(word_ushr (x:int64) 62)`
     then ASSUME_TAC(REWRITE_RULE[WORD_VAL] (AP_TERM `word:num->int64` h))
     else failwith "tag") THEN
  MP_TAC(REWRITE_RULE[ARITH;WORD_EQ;DIMINDEX_64] th) THEN
  DISCH_THEN HT_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_seal_ro_step `s:x86state` `t:x86state`;;

let ht_seal_route th args =
  MP_TAC(SPECL (ht_seal_args @ args) th) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_seal_ref;VAL_WORD;DIMINDEX_64;ARITH;ADD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ht_seal_work_tac;
    DISCH_THEN HT_CHAIN_TAC THENL
   [ASM_REWRITE_TAC[];ht_seal_lift `t:x86state` THEN ASM_REWRITE_TAC[HT_SEAL_TERMS;HT_SEAL_TYPES]]];;

let ht_seal_tm_step_spec =
 `!pc stack nb tb mb names types nodes fuel bound marks todo i x tm.
    ht_seal_visit pc stack nb tb mb names types nodes fuel bound /\
    ht_jobs_work (CONS (HInspect tm) todo) - 1 <= bound /\
    nodes (val i) tm /\ ht_key names types nodes x tm ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+188) /\ read R9 s = word 0 /\
          read R8 s = i /\ read R10 s = x /\ read RAX s = word_ushr x 62)
     (ht_seal_post pc (ht_seal_ok marks (CONS (HInspect tm) todo)))
     (ht_poly_keep stack)`;;

let HT_SEAL_TM_STEP = prove
 (ht_seal_tm_step_spec,
  let branch tag = ht_seal_dispatch (SPECL [`pc:num`;tag;`i:int64`;`x:int64`] HT_SEAL_TERM) in
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `tm:term` (cases "term")) THEN
  STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_shape] o MATCH_MP HT_KEY_FIELDS) THEN
  ht_seal_start THENL
   [branch `0` THEN ht_seal_route HT_SEAL_VAR [`i:int64`;`x:int64`;`a0:string`;`a1:type`];
    branch `1` THEN ht_seal_route HT_SEAL_ATOM [`x:int64`;`a:type`];
    branch `1` THEN ht_seal_route HT_SEAL_ATOM [`x:int64`;`a:type`];
    branch `2` THEN ht_seal_route HT_SEAL_SPLIT
      [`word 0:int64`;`x:int64`;`HInspect a0`;`HInspect a1`];
    branch `3` THEN ht_seal_route HT_SEAL_ENTER [`x:int64`;`Var a0 a1`;`a2:term`]]);;

let HT_SEAL_KINDS = prove
 (`~(word 1:int64 = word 2) /\ ~(word 1:int64 = word 0) /\ ~(word 2:int64 = word 0)`,
  CONV_TAC WORD_REDUCE_CONV);;

let ht_seal_type_branch gather =
  let k,job,action =
    if gather then `word 2:int64`,`HGather`,HT_SEAL_COLLECT
    else `word 1:int64`,`HCover`,HT_SEAL_COVER_VAR in
  let branch tag = ht_seal_dispatch (REWRITE_RULE[HT_SEAL_KINDS]
    (SPECL [`pc:num`;tag;k;`i:int64`;`x:int64`] HT_SEAL_TYPE)) in
  let base =
    branch `0` THEN
    FIRST_ASSUM (fun h -> HT_CHAIN_TAC (SPECL ht_seal_lists
         (REWRITE_RULE[ht_seal_done] (MATCH_MP HT_SEAL_DONE h)))) THENL
     [ASM_REWRITE_TAC[] THEN ht_seal_work_tac;ht_seal_lift `t:x86state` THEN REWRITE_TAC[HT_SEAL_TYPES]] in
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ty:type` (cases "type")) THEN
  STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tyshape] o MATCH_MP HT_TM_TYFIELDS) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_SEAL_DONE) THEN ht_seal_start THENL
   [branch `1` THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_CODES) THEN
    SUBGOAL_THEN `val(i:int64) < 2 EXP 32` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ht_seal_route action [`i:int64`;`a:string`];
    base;base;
    branch `2` THEN ht_seal_route HT_SEAL_SPLIT
      [k;`x:int64`;mk_comb(job,`a0:type`);mk_comb(job,`a1:type`)]];;

let ht_seal_ty1_spec =
 `!pc stack nb tb mb names types nodes fuel bound marks todo i x ty.
    ht_seal_visit pc stack nb tb mb names types nodes fuel bound /\
    ht_jobs_work (CONS (HCover ty) todo) - 1 <= bound /\
    types (val i) ty /\ ht_tykey names types x ty ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+81) /\ read R9 s = word 1 /\
          read R8 s = i /\ read R10 s = x /\ read RAX s = word_ushr x 62)
     (ht_seal_post pc (ht_seal_ok marks (CONS (HCover ty) todo)))
     (ht_poly_keep stack)`;;

let HT_SEAL_TY1 = prove (ht_seal_ty1_spec,ht_seal_type_branch false);;

let ht_seal_ty2_spec =
 `!pc stack nb tb mb names types nodes fuel bound marks todo i x ty.
    ht_seal_visit pc stack nb tb mb names types nodes fuel bound /\
    ht_jobs_work (CONS (HGather ty) todo) - 1 <= bound /\
    types (val i) ty /\ ht_tykey names types x ty ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+81) /\ read R9 s = word 2 /\
          read R8 s = i /\ read R10 s = x /\ read RAX s = word_ushr x 62)
     (ht_seal_post pc (ht_seal_ok marks (CONS (HGather ty) todo)))
     (ht_poly_keep stack)`;;

let HT_SEAL_TY2 = prove (ht_seal_ty2_spec,ht_seal_type_branch true);;
