(* Combine the machine pushes with the continuation for the next task. *)
needs "../../proof/seal_loop.ml";;

let HT_SEAL_SPACE = prove
 (`!pc stack d.
     nonoverlapping (word pc,417) (ht_visit_area stack,49152) ==>
       (d < 3072 ==> nonoverlapping (word pc,417) (ht_cell (ht_visit_area stack) d,8) /\
                     nonoverlapping (word pc,417) (ht_cell (ht_poly_area stack) d,8)) /\
       (d < 3071 ==> nonoverlapping (word pc,417) (ht_cell (ht_visit_area stack) d,16))`,
  REWRITE_TAC[ht_cell;ht_visit_area;ht_poly_area] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_SEAL_FIELDS = prove
 (`!x. val(ht_hi31 x) < 2 EXP 32 /\ val(ht_lo31 x) < 2 EXP 32`,
  REWRITE_TAC[ht_hi31;ht_lo31] THEN SIMP_TAC[VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_64;
    ARITH_RULE `32 <= 64`;REWRITE_RULE[DIMINDEX_32] (INST_TYPE [`:32`,`:N`] VAL_BOUND)]);;

let ht_seal_full_tac d upper wide =
  MP_TAC(SPECL [`pc:num`;d;upper;wide] HT_SEAL_FULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> ASSUME_TAC(SPEC `stack:int64` (MATCH_MP HT_POLY_SAVED (MATCH_MP HT_SEAL_SAVE th))))) THEN
  ht_seal_bad;;

let ht_seal_split_spec =
 `!pc stack nb tb mb names types nodes fuel bound marks todo k x l r.
    ht_seal_visit pc stack nb tb mb names types nodes fuel bound /\
    ht_jobs_work (CONS r (CONS l todo)) <= bound /\ val k < 2 EXP 32 /\
    ht_seal_ref types nodes k (ht_hi31 x) l /\ ht_seal_ref types nodes k (ht_lo31 x) r ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+331) /\ read R9 s = k /\ read R10 s = x)
     (ht_seal_post pc (ht_seal_ok marks (CONS r (CONS l todo)))) (ht_poly_keep stack)`;;

let HT_SEAL_SPLIT = prove
 (ht_seal_split_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "visit" o REWRITE_RULE[ht_seal_visit])
      STRIP_ASSUME_TAC) THEN ht_seal_start THEN
  ASM_CASES_TAC `LENGTH(todo:ht_seal_job list) < 3072` THENL
   [ALL_TAC;ht_seal_full_tac `LENGTH(todo:ht_seal_job list)` `F` `F`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP
    (SPECL [`pc:num`;`stack:int64`;`LENGTH(todo:ht_seal_job list)`] HT_SEAL_SPACE)) THEN
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(todo:ht_seal_job list)`;
               `k:int64`;`x:int64`] HT_SEAL_PAIR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_seal_params @ ht_seal_lists @
    [`s:x86state`;`t:x86state`;`k:int64`;`ht_hi31 x`;`l:ht_seal_job`]) HT_SEAL_RECORD_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HT_SEAL_FIELDS];STRIP_TAC] THEN
  REMOVE_THEN "visit" (MP_TAC o SPECL
     [`marks:ht_seal_job list`;`CONS (l:ht_seal_job) todo`;`k:int64`;`ht_lo31 x`;`r:ht_seal_job`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ht_seal_lift `t:x86state`]);;

let ht_seal_enter_spec =
 `!pc stack nb tb mb names types nodes fuel bound marks todo x v b.
    ht_seal_visit pc stack nb tb mb names types nodes fuel bound /\
    ht_jobs_work (CONS (HInspect v) (CONS (HInspect b) (CONS (HScope v) todo))) <= bound /\
    nodes (val(ht_hi31 x)) v /\ nodes (val(ht_lo31 x)) b ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+266) /\ read R9 s = word 0 /\ read R10 s = x)
     (ht_seal_post pc (ht_seal_ok marks
       (CONS (HInspect v) (CONS (HInspect b) (CONS (HScope v) todo))))) (ht_poly_keep stack)`;;

let HT_SEAL_ENTER = prove
 (ht_seal_enter_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "visit" o REWRITE_RULE[ht_seal_visit])
      STRIP_ASSUME_TAC) THEN ht_seal_start THEN
  ASM_CASES_TAC `LENGTH(todo:ht_seal_job list) < 3071` THENL
   [ALL_TAC;ht_seal_full_tac `LENGTH(todo:ht_seal_job list)` `F` `T`] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT2 o MATCH_MP
    (SPECL [`pc:num`;`stack:int64`;`LENGTH(todo:ht_seal_job list)`] HT_SEAL_SPACE)) THEN
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(todo:ht_seal_job list)`;`x:int64`] HT_SEAL_SCOPE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_seal_params @ ht_seal_lists @
    [`s:x86state`;`t:x86state`;`ht_hi31 x`;`ht_lo31 x`;`v:term`;`b:term`]) HT_SEAL_RECORD_SCOPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HT_SEAL_FIELDS];STRIP_TAC] THEN
  REMOVE_THEN "visit" (MP_TAC o SPECL
     [`marks:ht_seal_job list`;`CONS (HInspect b) (CONS (HScope v) todo)`;
      `word 0:int64`;`ht_hi31 x`;`HInspect v`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_seal_ref];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ht_seal_lift `t:x86state`]);;

let ht_seal_collect_spec =
 `!pc stack nb tb mb names types nodes fuel bound marks todo i y.
    ht_seal_done pc stack nb tb mb names types nodes fuel bound /\
    ht_jobs_work todo <= bound /\
    types (val i) (Tyvar y) /\ val i < 2 EXP 32 ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+118) /\
          read RAX s = ht_seal_word (word 1) i)
     (ht_seal_post pc (ht_seal_ok (CONS (HCover (Tyvar y)) marks) todo)) (ht_poly_keep stack)`;;

let HT_SEAL_COLLECT = prove
 (ht_seal_collect_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "done" o REWRITE_RULE[ht_seal_done])
      STRIP_ASSUME_TAC) THEN ht_seal_start THEN
  ASM_CASES_TAC `LENGTH(marks:ht_seal_job list) < 3072` THENL
   [ALL_TAC;ht_seal_full_tac `LENGTH(marks:ht_seal_job list)` `T` `F`] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP
    (SPECL [`pc:num`;`stack:int64`;`LENGTH(marks:ht_seal_job list)`] HT_SEAL_SPACE)) THEN
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(marks:ht_seal_job list)`;
               `ht_seal_word (word 1) i`] HT_SEAL_ADD) THEN
  REWRITE_TAC[HT_SEAL_AREA] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_seal_params @ ht_seal_lists @
    [`s:x86state`;`t:x86state`;`word 1:int64`;`i:int64`;`HCover (Tyvar y)`]) HT_SEAL_RECORD_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_seal_ref;VAL_WORD_1;ARITH];STRIP_TAC] THEN
  REMOVE_THEN "done" (HT_CHAIN_TAC o SPECL
     [`CONS (HCover (Tyvar y)) marks`;`todo:ht_seal_job list`]) THENL
   [ASM_REWRITE_TAC[];ht_seal_lift `t:x86state`]);;
