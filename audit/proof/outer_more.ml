(* The same descriptor row supplies the name even for t, when
   the cursor has advanced by a full row. *)
needs "../../proof/outer_compare.ml";;
needs "../../proof/flex_match.ml";;

let HT_FZ_CURSOR = prove
 (`!intro root i. ht_fz_pin intro (ht_pin_at root (if intro then i else SUC i)) = ht_pin_at root i`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN
  REWRITE_TAC[ht_fz_pin;CONJUNCT1(SPEC_ALL HT_PIN_CURSOR)] THEN CONV_TAC WORD_RULE);;

let HT_FZ_NODES = prove
 (`!nb tb mb names types nodes s. ht_goal_graph nb tb mb names types nodes s ==> ht_codes nodes`,
  REWRITE_TAC[ht_goal_graph;ht_dag] THEN MESON_TAC[]);;

let ht_outer_more_spec =
 `!pc stack layout root pins symbols nc env tys tms names types nodes s
    intro i na ys ip iw tp tw name pin.
    ht_outer_compare_place pc stack layout root pins /\
    nonoverlapping (symbols,8*SUC nc) (ht_oc_area stack,3146120) /\ nc = ht_outer_names layout /\
    ht_sg_stores layout tys tms names types nodes s /\
    read (memory :> bytes64 (word_add (FST layout) (word 368))) s = symbols /\
    ht_od_table symbols nc env tms s /\ ht_pins root pins s /\
    i < LENGTH pins /\ EL i pins = ((na,ys),(ip,iw),(tp,tw)) /\
    LENGTH ys < 2 EXP 64 /\ MAP val ys = ht_text name /\ ~(name = "") /\
    pin = ht_pin_at root (if intro then i else SUC i) ==>
    ht_fz_more intro stack (FST layout) pin name env tms names types nodes s`;;

let HT_OUTER_MORE = prove
 (ht_outer_more_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_compare_place;LET_DEF;LET_END_DEF;ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = `nc:num`
     then SUBST_ALL_TAC h else failwith "capacity") THEN
  let args = [mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] in
  let w = `[(ht_oc_area stack,3146120)]` and s = `s:x86state` and t = `t:x86state` in
  MP_TAC(SPECL (args @ [s]) HT_OUTER_NAMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  REWRITE_TAC[ht_fz_more] THEN MAP_EVERY EXISTS_TAC
   [`na:int64`;`ys:byte list`;`symbols:int64`;mk_icomb(`ht_outer_names`,hd args)] THEN
  ASM_REWRITE_TAC[HT_FZ_CURSOR] THEN X_GEN_TAC t THEN DISCH_TAC THEN
  MP_TAC(SPECL (args @ [s;t;`stack:int64`]) HT_OUTER_REFS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_FZ_NODES) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_CTX_WORDS) THEN
  MP_TAC(SPECL [`root:int64`;`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;w;s;t]
    HT_PINS_KEEP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_pins] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[ht_pin_fields] THEN STRIP_TAC THEN
  MP_TAC(SPECL [mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),`word 368:int64`);w;s;t]
     HT_OUTER_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];DISCH_TAC] THEN
  ASM_REWRITE_TAC[ht_fx_lookup] THEN
  MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC s THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC w THEN ASM_REWRITE_TAC[ALL]);;
