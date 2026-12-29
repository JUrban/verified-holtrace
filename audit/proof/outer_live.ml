(* The name capacity bounds every suffix ID. The symbol table,
   graph and declaration cursor survive both parsing and comparison. *)
needs "../../proof/outer_guard.ml";;
needs "../../proof/outer_refs.ml";;

let ht_outer_live_place = new_definition
 `ht_outer_live_place pc stack layout symbols nc <=>
    let ctx = FST layout in
    let area = ht_oc_area stack,3146120 in
    ht_space layout /\ nc = ht_outer_names layout /\
    nonoverlapping (ctx,408) (symbols,8*SUC nc) /\
    ALLPAIRS nonoverlapping [(ctx,408);(symbols,8*SUC nc)] [(word pc,3578);(stack,8)] /\
    nonoverlapping (word pc,3578) (word_sub stack (word 8),8) /\
    nonoverlapping (word pc,3578) area /\
    nonoverlapping (stack,8) area /\
    nonoverlapping (symbols,8*SUC nc) area /\
    nonoverlapping area (ctx,408) /\
    ALL (nonoverlapping area) (ht_regions layout)`;;

let ht_outer_live_spec =
 `!pc stack ra layout symbols nc env tys tms names types nodes pin leftn s.
    ht_outer_live_place pc stack layout symbols nc /\
    read RBX s = FST layout /\
    bytes_loaded s (word pc) ht_opaquegate_mc /\ read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add (FST layout) (word 368))) s = symbols /\
    read (memory :> bytes64 (word_add (FST layout) (word 376))) s = pin /\
    read (memory :> bytes64 (word_add (FST layout) (word 384))) s = word(SUC leftn) /\
    ht_od_table symbols nc env tms s /\ ht_sg_stores layout tys tms names types nodes s ==>
    ht_ou_live pc stack ra (FST layout) symbols nc env tms names types nodes pin leftn s`;;

let HT_OUTER_LIVE = prove
 (ht_outer_live_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_live_place;LET_DEF;LET_END_DEF;ht_ou_live] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = `nc:num`
     then SUBST_ALL_TAC h else failwith "capacity") THEN
  let args = [mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] in
  let w = `[(ht_oc_area stack,3146120)]` and s = `s:x86state` and t = `t:x86state` in
  MP_TAC(SPECL (args @ [s]) HT_OUTER_NAMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL (args @ [s]) HT_SG_TABLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC t THEN DISCH_TAC THEN
  MP_TAC(SPECL (args @ [s;t;`stack:int64`]) HT_OUTER_REFS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_CTX_WORDS) THEN
  REWRITE_TAC[ht_ou_data] THEN
  MAP_EVERY (fun q -> MP_TAC(SPECL [q;w;s;t] HT_OUTER_WORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];DISCH_THEN SUBST1_TAC])
    (`stack:int64`::map (fun off -> mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),off))
        [`word 368:int64`;`word 376:int64`;`word 384:int64`]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[ALL;fst HT_OG_EXEC;ht_input;GSYM bytes_loaded];
    MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC s THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC w THEN ASM_REWRITE_TAC[ALL]]);;
