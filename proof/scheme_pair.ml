(* Induct on the unfolded work of the pattern types. The register may
   decrease or stay fixed. Only the logical bound needs to decrease. *)
needs "../../proof/scheme_variable.ml";;

let ht_poly_fun_spec =
 `!pc stack tb names types fuel bound il pending x y m n u v.
    ht_poly_pair pc stack tb names types fuel bound /\
    (ht_scheme_work pending + ht_type_work m) + ht_type_work n <= bound /\ LENGTH pending < 3072 /\
    types (val(ht_hi31 x)) m /\ types (val(ht_lo31 x)) n /\
    types (val(ht_hi31 y)) u /\ types (val(ht_lo31 y)) v ==>
    ensures x86
     (\s. ht_poly_state pc stack tb names types il pending s /\ read RBP s = fuel /\
          read RIP s = word(pc+119) /\ read R8 s = x /\ read R9 s = y)
     (ht_poly_post pc (ht_poly_sat il (APPEND pending [(Fun u v,Fun m n)]))) (ht_poly_keep stack)`;;

let ht_poly_step_spec =
 `!pc stack tb names types bound.
    (!k. k < bound ==> !rb. ht_poly_pair pc stack tb names types rb k)
    ==> !fuel. ht_poly_pair pc stack tb names types fuel bound`;;

let HT_POLY_SPLIT = prove
 (ht_poly_fun_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pair" o REWRITE_RULE[ht_poly_pair])
      STRIP_ASSUME_TAC) THEN ht_poly_start THEN
  MP_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(pending:(type#type)list)`;
               `x:int64`;`y:int64`] HT_POLY_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (prove
     (`!p w d. nonoverlapping (p:int64,300) (w,49152) /\ d < 3072 ==>
                nonoverlapping (p,300) (ht_cell w d,8)`,
      REWRITE_TAC[ht_cell] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC)) THEN ASM_REWRITE_TAC[];
                  DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_poly_params @ ht_poly_lists @
    [`s:x86state`;`t:x86state`;`ht_hi31 x`;`ht_hi31 y`;`m:type`;`u:type`]) HT_POLY_RECORD_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  REMOVE_THEN "pair" (MP_TAC o SPECL
     [`il:(type#type)list`;`APPEND (pending:(type#type)list) [(u,m)]`;`ht_lo31 x`;`ht_lo31 y`;`n:type`;`v:type`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[HT_SCHEME_WORK_APPEND;ht_scheme_work;SND;ADD_CLAUSES];ht_poly_lift `t:x86state` THEN MATCH_ACCEPT_TAC (SPEC_ALL HT_POLY_FUN)]);;

let HT_POLY_LEAF = prove
 (`!names types t k i j. ht_tyshape names types t (val(k:int64)) i j ==>
    (k = word 0 ==> !il. TYPE_SUBST il t = t) /\
    (k = word 1 ==> !il. TYPE_SUBST il t = REV_ASSOCD t il t) /\
    (~(k = word 0) /\ ~(k = word 1) ==> ?m n. t = Fun m n /\ types i m /\ types j n)`,
  MESON_TAC[HT_TM_DOMAIN]);;

let HT_POLY_IND = prove
 (`!names types y r. ht_tykey names types y r /\ ~(y = word 1) ==> ~(r = Ind)`,
  REWRITE_TAC[ht_tykey] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o check (fun th -> fst(strip_comb(concl th)) = `ht_tyshape`)) THEN
  ASM_REWRITE_TAC[ht_tyshape] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(y:int64 = word 1)` THEN ASM_REWRITE_TAC[ht_pack] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HT_POLY_STEP = prove
 (ht_poly_step_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "prev") THEN GEN_TAC THEN GEN_REWRITE_TAC I [ht_poly_pair] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_poly_start THEN
  let root i t = MATCH_MP HT_TM_TYFIELDS (MP (SPECL [i;t] (ASSUME
      `!i a. types (val i) a ==> ht_tykey names types (read (memory :> bytes64 (ht_key_addr tb i)) s) a`))
      (ASSUME (vsubst[i,`i:int64`;t,`t:type`] `(types:num->type->bool) (val(i:int64)) t`))) in
  STRIP_ASSUME_TAC(MATCH_MP HT_POLY_LEAF (root `a:int64` `l:type`)) THEN
  LABEL_TAC "right" (root `b:int64` `r:type`) THEN
  let x = `read (memory :> bytes64 (ht_key_addr tb a)) s` in
  let y = `read (memory :> bytes64 (ht_key_addr tb b)) s` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`tb:int64`;`a:int64`;`b:int64`;x;y;
    `word(LENGTH(pending:(type#type)list)):int64`;`fuel:int64`;`stack:int64`;
    `word(LENGTH(il:(type#type)list)):int64`] HT_POLY_ROUTE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_POLY_ROUTE_KEEP)) THEN ht_poly_static `s:x86state` `t:x86state` THEN
  SUBGOAL_THEN `ht_poly_state pc stack tb names types il pending t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_POLY_MOVE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL [DISCH_TAC THEN ht_poly_bad;ALL_TAC] THEN
  SUBGOAL_THEN `ht_scheme_work pending <= bound - 1 /\ 0 < bound` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `l:type` HT_TYPE_WORK_POS) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REMOVE_THEN "prev" (fun ih ->
    let pair = SPEC `ht_decl_after fuel`
      (MP (SPEC `bound - 1` ih) (MATCH_MP (ARITH_RULE `0 < n ==> n - 1 < n`)
        (ASSUME `0 < bound`))) in
    ASSUME_TAC pair THEN ASSUME_TAC(MATCH_MP HT_POLY_DONE pair)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  COND_CASES_TAC THENL
   [COND_CASES_TAC THEN DISCH_TAC THENL [ALL_TAC;ht_poly_bad] THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
      let c = MP th h in if is_forall(concl c) then ASSUME_TAC c else failwith "leaf")) THEN
    FIRST_ASSUM(fun th -> HT_CHAIN_TAC(SPECL ht_poly_lists (REWRITE_RULE[ht_poly_done] th))) THENL
     [ASM_REWRITE_TAC[];ht_poly_lift `t:x86state`] THEN
    DISCH_TAC THEN MATCH_MP_TAC HT_POLY_PASS THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`types:num->type->bool`;`b:int64`;`a:int64`;`r:type`;`l:type`] HT_TM_TYPE_ID) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL [DISCH_TAC THEN ht_poly_bad;ALL_TAC] THEN
  SUBGOAL_THEN `~(r = Ind)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_POLY_IND THEN MAP_EVERY EXISTS_TAC
      [`names:num->string->bool`;`types:num->type->bool`;y] THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  let args = ht_poly_params @ [`ht_decl_after fuel`;`bound - 1`] @ ht_poly_lists in
  COND_CASES_TAC THENL
   [STRIP_TAC THEN MP_TAC(SPECL (args @ [`a:int64`;`b:int64`;`l:type`;`r:type`]) HT_POLY_VAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                    DISCH_THEN HT_CHAIN_TAC] THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[ht_poly_go]) THEN ASM_REWRITE_TAC[ht_poly_go;ht_poly_area];
      ht_poly_lift `t:x86state`];ALL_TAC] THEN
  COND_CASES_TAC THENL [STRIP_TAC;DISCH_TAC THEN ht_poly_bad] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun g -> FIRST_ASSUM(fun h ->
     STRIP_ASSUME_TAC(MP th (CONJ g h))))) THEN
  REMOVE_THEN "right" (fun th -> FIRST_ASSUM(fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TM_FUN (CONJ th (CONJUNCT1 h))))) THEN
  SUBGOAL_THEN `LENGTH(pending:(type#type)list) < 3072` ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word(LENGTH(pending:(type#type)list)):int64) = LENGTH pending` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];ALL_TAC] THEN
  MP_TAC(SPECL (args @ [x;y;`m:type`;`n:type`;`m':type`;`n':type`]) HT_POLY_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ht_scheme_work pending + ht_type_work l <= bound` THEN
    ASM_REWRITE_TAC[ht_type_work] THEN ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ht_poly_lift `t:x86state`]);;

let HT_POLY_PAIRS = prove
 (`!pc stack tb names types bound fuel. ht_poly_pair pc stack tb names types fuel bound`,
  MAP_EVERY X_GEN_TAC ht_poly_params THEN MATCH_MP_TAC num_WF THEN
  MATCH_ACCEPT_TAC (SPECL ht_poly_params HT_POLY_STEP));;
