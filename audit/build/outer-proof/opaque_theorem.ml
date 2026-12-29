(* The active definition claim. Decode one term, check the exact
   theorem, then append its slot to the theorem store. *)
needs "../outer-proof/opaque_read_slot.ml";;
needs "../../proof/flex_match.ml";;

let ht_ot_frame = new_definition
 `ht_ot_frame stack ctx cells ends room limit s t <=>
    ht_claim_regs s t /\
    ht_protected [(ht_oc_area stack,3146120); (word_add ctx (word 176),8);
        (word_add ctx (word 392),8);(cells,8*room);(ends,8*(limit+1))] s t`;;

let HT_OT_JOIN = prove
 (`!stack ctx cells ends room limit s t u.
    ht_oc_saved stack s t /\ ht_ob_effect ctx cells ends room limit t u ==>
    ht_ot_frame stack ctx cells ends room limit s u`,
  REWRITE_TAC[ht_oc_saved;ht_ob_effect;ht_ot_frame;ht_claim_regs;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `read (memory :> bytes(a,n)) t` THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OT_REJECT = prove
 (`!stack ctx cells ends room limit s t u.
    ht_oc_saved stack s t /\ ht_sm_return_frame t u ==>
    ht_ot_frame stack ctx cells ends room limit s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_OT_JOIN THEN EXISTS_TAC `t:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OB_REJECT THEN EXISTS_TAC `t:x86state` THEN
  ASM_REWRITE_TAC[ht_og_saved;ht_claim_regs]);;

let ht_ot_data = new_definition
 `ht_ot_data pc stack ra ctx cells ends used room limit tms db s <=>
    bytes_loaded s (word pc) ht_opaquegate_mc /\ read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
    ht_archive cells ends used tms db s`;;

let ht_ot_step = new_definition
 `ht_ot_step env name rhs tys tms db labels bs <=>
    ht_opaque_advance (CONS 116 (MAP val (bs:byte list))) (CONS (name,rhs) env,T,tys,tms,db,labels,NONE) =
    SOME(CONS (name,rhs) env,F,tys,tms,CONS ([],ht_defeq name rhs) db,labels,NONE)`;;

let HT_FZ_CLAIM_CASE = prove
 (`!ws env name rhs tm.
    (ws = [] \/ MAP val ws = ht_expected_term (ht_defeq name rhs)) /\
    ht_fz_valid F (CONS (name,rhs) env) name ws tm ==>
    tm = ht_defeq name rhs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_fz_valid;ht_fx_valid;ht_origin;option_INJ] THEN
  SUBGOAL_THEN `!t. ~(ht_expected_term t = [])` ASSUME_TAC THENL
   [MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_expected_term;NOT_CONS_NIL];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pattern") (DISJ_CASES_THEN MP_TAC)) THENL
   [REMOVE_THEN "pattern" (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[MAP;HT_EXPECT_INJ] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[ht_defeq]]);;

let ht_ot_publish_spec =
 `!pc entry stack ra ctx pin nb tb mb ptr ws names types nodes tms a bs tbl
    cells ends used room limit db env name rhs result.
    ht_ob_layout pc stack ctx cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    (ws = [] \/ MAP val ws = ht_expected_term (ht_defeq name rhs)) /\
    (!i. ht_decode_slot (LENGTH tms) (MAP val bs) = SOME(i,[]) /\ ht_slot tms i (ht_defeq name rhs) ==> result) ==>
    ensures x86
     (\s. ht_oc_ready F pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
          ht_fz_more F stack ctx pin name (CONS (name,rhs) env) tms names types nodes s /\
          ht_ox_source F pc stack ctx pin a bs (word 0) [] tbl (LENGTH tms) s /\
          (!t. ht_protected [(ht_oc_area stack,3146120)] s t ==>
               ht_ot_data pc stack ra ctx cells ends used room limit tms db t) /\
          read RIP s = word(pc+607) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ used < room /\ LENGTH db < limit /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
           read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
           ht_archive cells ends (SUC used) tms (CONS ([],ht_defeq name rhs) db) s /\
           result))
     (ht_ot_frame stack ctx cells ends room limit)`;;

let HT_OT_PUBLISH = prove
 (ht_ot_publish_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`F`;`pc:num`;`entry:num`;`stack:int64`;`ctx:int64`;`pin:int64`;
    `nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`;`ws:int16 list`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;`tms:term list`;`a:int64`;`bs:byte list`;
    `word 0:int64`;`[]:byte list`;`tbl:int64`;`name:string`;`CONS (name:string,rhs:term) env`] HT_FZ_MATCH) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_oc_saved;ht_claim_regs](ASSUME `ht_oc_saved stack s t`)) THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `t:x86state`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_ot_data])] THEN
  STRIP_TAC THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_OD_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OT_REJECT THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tm = ht_defeq name rhs` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC HT_FZ_CLAIM_CASE THEN MAP_EVERY EXISTS_TAC [`ws:int16 list`;`env:(string#term)list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `result:bool` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`cells:int64`;`ends:int64`;
    `used:num`;`room:num`;`limit:num`;`tms:term list`;`db:(term list#term) list`;`i:num`;
    `ht_defeq name rhs`] HT_OB_COMMIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_OT_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_ot_claim_spec =
 `!pc entry stack ra ctx pin nb tb mb ptr ws names types nodes tms a bs tbl
    cells ends used room limit db env name rhs tys labels.
    ht_ob_layout pc stack ctx cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ht_history (CONS (name,rhs) env) /\ (ws = [] \/ MAP val ws = ht_expected_term (ht_defeq name rhs)) ==>
    ensures x86
     (\s. ht_oc_ready F pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
          ht_fz_more F stack ctx pin name (CONS (name,rhs) env) tms names types nodes s /\
          ht_ox_source F pc stack ctx pin a bs (word 0) [] tbl (LENGTH tms) s /\
          (!t. ht_protected [(ht_oc_area stack,3146120)] s t ==>
               ht_ot_data pc stack ra ctx cells ends used room limit tms db t) /\
          read RIP s = word(pc+607) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ used < room /\ LENGTH db < limit /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
           read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
           ht_archive cells ends (SUC used) tms (CONS ([],ht_defeq name rhs) db) s /\
           ht_ot_step env name rhs tys tms db labels bs))
     (ht_ot_frame stack ctx cells ends room limit)`;;

let HT_OT_CLAIM = prove
 (ht_ot_claim_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  let args,_ = strip_forall ht_ot_claim_spec in
  MATCH_MP_TAC (SPECL (butlast(butlast args) @ [`ht_ot_step env name rhs tys tms db labels bs`])
    HT_OT_PUBLISH) THEN ASM_REWRITE_TAC[ht_ot_step] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_OP_PUBLISH THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;
