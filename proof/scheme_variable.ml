(* The assignment list is extended only for a variable absent from
   its domain. In particular identity assignments are retained. *)
needs "../../proof/scheme_loop.ml";;

let ht_poly_hit_spec =
 `!pc stack tb names types fuel bound il pending b l r i.
    ht_poly_done pc stack tb names types fuel bound /\ ht_scheme_work pending <= bound /\
    (!k. TYPE_SUBST k l = REV_ASSOCD l k l) /\ MEM l (MAP SND il) /\
    types (val b) r /\ types (val(ht_lo31 i)) (REV_ASSOCD l il l) ==>
    ensures x86
     (\s. ht_poly_state pc stack tb names types il pending s /\ read RBP s = fuel /\
          read RIP s = word(pc+242) /\ read R9 s = i /\ read RDX s = b)
     (ht_poly_post pc (ht_poly_sat il (APPEND pending [(r,l)]))) (ht_poly_keep stack)`;;

let ht_poly_miss_spec =
 `!pc stack tb names types fuel bound il pending a b l r.
    ht_poly_done pc stack tb names types fuel bound /\ ht_scheme_work pending <= bound /\
    (!k. TYPE_SUBST k l = REV_ASSOCD l k l) /\ ~(MEM l (MAP SND il)) /\
    ~(r = Ind) /\ types (val a) l /\ types (val b) r ==>
    ensures x86
     (\s. ht_poly_state pc stack tb names types il pending s /\ read RBP s = fuel /\
          ht_poly_go pc 218 a b s /\ read RAX s = ht_cell (ht_poly_area stack) (LENGTH il))
     (ht_poly_post pc (ht_poly_sat il (APPEND pending [(r,l)]))) (ht_poly_keep stack)`;;

let ht_poly_var_spec =
 `!pc stack tb names types fuel bound il pending a b l r.
    ht_poly_done pc stack tb names types fuel bound /\ ht_scheme_work pending <= bound /\
    (!k. TYPE_SUBST k l = REV_ASSOCD l k l) /\ ~(r = Ind) /\ types (val a) l /\ types (val b) r ==>
    ensures x86
     (\s. ht_poly_state pc stack tb names types il pending s /\ read RBP s = fuel /\
          ht_poly_go pc 189 a b s /\ read RAX s = ht_poly_area stack /\ read R11 s = word(LENGTH il))
     (ht_poly_post pc (ht_poly_sat il (APPEND pending [(r,l)]))) (ht_poly_keep stack)`;;

let ht_poly_doit =
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "done" o REWRITE_RULE[ht_poly_done])
      STRIP_ASSUME_TAC) THEN ht_poly_start;;

let ht_poly_read_tac th =
  ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_poly_saved] th) THEN
  ASSUME_TAC(SPEC `stack:int64` (MATCH_MP HT_POLY_SAVED th));;

let HT_POLY_BOUND_OK = prove
 (ht_poly_hit_spec,
  ht_poly_doit THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`i:int64`;`b:int64`] HT_POLY_BOUND) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (ht_poly_read_tac o MATCH_MP HT_POLY_SAVE)) THEN
  COND_CASES_TAC THEN DISCH_TAC THENL [ALL_TAC;ht_poly_bad] THEN
  REMOVE_THEN "done" (HT_CHAIN_TAC o SPECL ht_poly_lists) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_POLY_CONTINUE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ht_poly_lift `t:x86state`] THEN
  DISCH_TAC THEN MATCH_MP_TAC HT_POLY_HIT THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`types:num->type->bool`;`b:int64`;`ht_lo31 i`;`r:type`;
     `REV_ASSOCD (l:type) il l`] HT_TM_TYPE_ID) THEN ASM_REWRITE_TAC[]);;

let HT_POLY_FRESH = prove
 (ht_poly_miss_spec,
  ht_poly_doit THEN
  ASM_CASES_TAC `LENGTH(il:(type#type)list) = 3072` THENL
   [HT_CHAIN_TAC(SPEC `pc:num` HT_POLY_FULL) THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_poly_go];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ht_poly_read_tac o MATCH_MP HT_POLY_SAVE)) THEN ht_poly_bad;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(il:(type#type)list) < 3072` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`ht_cell (ht_poly_area stack) (LENGTH(il:(type#type)list))`;
          `LENGTH(il:(type#type)list)`;`a:int64`;`b:int64`] HT_POLY_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_visit_area]) THEN
    REWRITE_TAC[ht_cell;ht_poly_area] THEN NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_poly_params @ ht_poly_lists @
    [`s:x86state`;`t:x86state`;`a:int64`;`b:int64`;`l:type`;`r:type`]) HT_POLY_RECORD_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  REMOVE_THEN "done" (HT_CHAIN_TAC o SPECL
     [`APPEND (il:(type#type)list) [(r,l)]`;`pending:(type#type)list`]) THENL
   [ASM_REWRITE_TAC[];ht_poly_lift `t:x86state`] THEN
  DISCH_TAC THEN MATCH_MP_TAC HT_POLY_MISS THEN ASM_REWRITE_TAC[]);;

let HT_POLY_VAR = prove
 (ht_poly_var_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_poly_start THEN
  MP_TAC(SPECL [`il:(type#type)list`;`pc:num`;`types:num->type->bool`;`read memory s`;
       `ht_poly_area stack`;`a:int64`;`l:type`] HT_POLY_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_poly_go]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_poly_read_tac) THEN
  let args = ht_poly_params @ [`fuel:int64`;`bound:num`] @ ht_poly_lists in
  COND_CASES_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL (args @ [`b:int64`;`l:type`;`r:type`;`read R9 t`]) HT_POLY_BOUND_OK);
    MP_TAC(SPECL (args @ [`a:int64`;`b:int64`;`l:type`;`r:type`]) HT_POLY_FRESH)] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC;
                  ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ALL_TAC;ht_poly_lift `t:x86state`;ALL_TAC;ht_poly_lift `t:x86state`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ht_poly_go]) THEN ASM_REWRITE_TAC[ht_poly_go] THEN
  MATCH_MP_TAC HT_POLY_CONTINUE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;
