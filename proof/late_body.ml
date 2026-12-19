(* Enter the claim reader directly with the ordinary ten-rule state. *)
needs "../../proof/outer_inner.ml";;

let ht_late_body_spec =
 `!allow a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ns more.
    ht_ev_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids /\
    ht_ev_safe_for allow stack layout cells ends room limit pool base cap more ==>
    let body = word_sub stack (word 24) in
    let ctx = FST layout in
    let save = ht_ev_save pc ctx lb lc lh ids (ht_ev_extra more (ht_drive_saved stack ra b x y)) ns in
    let run = ht_i_state pool pc body layout classes
        (ht_ic_areas (word_sub body (word 8)) ctx cells ends room limit pool)
        base cap cells ends room limit (APPEND ht_ready_mc ht_ten_tail) save in
    ht_i_t_contract pc body ctx run save`;;

let HT_LATE_BODY = prove
 (ht_late_body_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ev_place;ht_ev_safe_for;ht_suite_layout;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN REWRITE_TAC[ht_i_state] THEN
  MATCH_MP_TAC (REWRITE_RULE[ht_i_state] (SPEC `ht_ten_tail` HT_IC_CLOSE)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_SUITE_TEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ic_shared;ht_ic_place;ht_ic_pass;LET_DEF;LET_END_DEF] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_ic_shared`)) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_EV_KEEP THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXTRA_KEEP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_IC_SAVED THEN
  MAP_EVERY EXISTS_TAC [`pc:num`;mk_var("layout",type_of ht_layout_tm);
     `classes:int64`;`APPEND ht_ready_mc ht_ten_tail`] THEN ASM_REWRITE_TAC[]);;

let HT_LATE_RESTRICT = prove
 (`!pc stack ctx run save writes.
    ht_i_t_contract pc stack ctx run save ==>
    ht_i_t_contract pc stack ctx (ht_ev_restrict ctx writes run) save`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_i_t_contract;ht_ev_restrict] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(fun h -> FIRST_ASSUM (fun th ->
    LABEL_TAC "packet" (MATCH_MP th h)) THEN MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  REWRITE_TAC[hoare] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "packet" HT_CALL_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> ASSUME_TAC
    (MATCH_MP HT_ROOM_FOR_TAIL (CONJ th h)))) THEN ASM_REWRITE_TAC[]);;

let HT_LATE_LABELS = prove
 (`!pc stack ctx run save keep.
    (!ns. ht_i_t_contract pc stack ctx (run ns) (save ns)) /\
    (!ns s. save ns s ==> keep s) ==>
    ht_i_t_contract pc stack ctx (ht_with_exports run) keep`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_i_t_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inner") (LABEL_TAC "save")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hoare] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "inner" (fun th -> MP_TAC(SPECL
    [`ht_exports_of st`;`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
     `bs:byte list`;`a:int64`;`c:byte`;`xs:byte list`;`rest:byte list`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_MESON_TAC[ht_with_exports];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (fun h -> USE_THEN "save" (ASSUME_TAC o C MATCH_MP h))
      (DISJ_CASES_THEN STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN FIRST_ASSUM (fun h ->
    let t = rhs(concl h) in if is_comb t && fst(dest_const(rator t)) = "SOME"
    then EXISTS_TAC (rand t) else failwith "next state") THEN
  ASM_REWRITE_TAC[ht_with_exports] THEN
  FIRST_ASSUM (fun h -> ASSUME_TAC(MATCH_MP HT_EXPORT_UNCHANGED
    (CONJ (ARITH_RULE `~(116=47)`) h))) THEN ASM_REWRITE_TAC[]);;
