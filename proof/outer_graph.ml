(* Derive the symbol and scheme lookups from the actual dictionary
   fields. All IDs, including type scheme variables, come from these
   stores. The symbol capacity is indexed by the name dictionary. *)
needs "../../proof/outer_invoke.ml";;

let ht_outer_names = new_definition
 `ht_outer_names layout = FST(SND(SND layout))`;;

let HT_OUTER_NAMES = prove
 (`!layout tys tms names types nodes s.
    ht_space layout /\ ht_sg_stores layout tys tms names types nodes s ==>
    ht_outer_names layout < 2 EXP 31 /\ ht_codes names /\
    (!i name. names i name ==> i <= ht_outer_names layout)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_sg_stores;ht_names_store;ht_dictionary;
      ht_outer_names;FST;SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ht_graph];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(ns:int64 list)` THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM (fun h -> FIRST_ASSUM (fun d ->
    MATCH_ACCEPT_TAC(CONJUNCT2(MATCH_MP HT_GRAPH_BOUND (CONJ h d))))));;

let HT_OUTER_TYPES = prove
 (`!nb tb mb names types nodes s.
    ht_goal_graph nb tb mb names types nodes s ==>
    ht_codes types /\ (!i a. types i a ==> i < 2 EXP 31) /\
    (!i a. types (val i) a ==> ht_tykey names types (read (memory :> bytes64 (ht_key_addr tb i)) s) a)`,
  REWRITE_TAC[ht_goal_graph] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ht_graph];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `LENGTH(ks:int64 list)` THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM (fun h -> FIRST_ASSUM (fun d ->
      MATCH_ACCEPT_TAC(CONJUNCT2(MATCH_MP HT_GRAPH_BOUND (CONJ h d)))));
    REPEAT STRIP_TAC THEN MATCH_MP_TAC (ISPEC `ht_tykey names` HT_GRAPH_FETCH) THEN
    MAP_EVERY EXISTS_TAC [`ks:int64 list`;`i:int64`;`tb:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[]]);;

let ht_outer_graph_spec =
 `!layout tys tms names types nodes tb s.
    ht_space layout /\ ht_sg_stores layout tys tms names types nodes s /\
    read (memory :> bytes64 (word_add (FST layout) (word 32))) s = tb ==>
    ht_od_graph (FST layout) names types nodes s /\
    (!i t. ht_slot tms i t ==> nodes (val(word_ushr (ht_og_slot (FST layout) i s) 32)) t) /\
    ht_codes types /\ (!i a. types i a ==> i < 2 EXP 31) /\
    (!i a. types (val i) a ==> ht_tykey names types (read (memory :> bytes64 (ht_key_addr tb i)) s) a)`;;

let HT_OUTER_GRAPH = prove
 (ht_outer_graph_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_SG_TABLES (CONJ (CONJUNCT1 h) (CONJUNCT1(CONJUNCT2 h)))) THEN
    MP_TAC(CONJUNCT2(CONJUNCT2 h))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_OD_GRAPH THEN MAP_EVERY EXISTS_TAC [`nb:int64`;`tb':int64`;`mb:int64`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_GOAL_ROOT THEN
    MAP_EVERY EXISTS_TAC [`nb:int64`;`tb':int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ht_og_slot;ht_cell] THEN MATCH_MP_TAC HT_SLOT_READ THEN
    MAP_EVERY EXISTS_TAC [`tms:term list`;`raw:int64 list`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP HT_OUTER_TYPES)]);;

let HT_OUTER_PROTECTED_TRANS = prove
 (`!writes s t u. ht_protected writes s t /\ ht_protected writes t u ==> ht_protected writes s u`,
  REWRITE_TAC[ht_protected] THEN MESON_TAC[]);;

let ht_outer_poly_spec =
 `!pc stack layout tys tms names types nodes tb s.
    nonoverlapping (word(pc+2197),300) (ht_visit_area stack,49152) /\
    ht_space layout /\
    (!t. ht_protected [(ht_visit_area stack,49152)] s t ==>
         bytes_loaded t (word pc) ht_opaquegate_mc /\
         ht_sg_stores layout tys tms names types nodes t /\
         read (memory :> bytes64 (word_add (FST layout) (word 32))) t = tb) ==>
    ht_poly_site (pc+2197) stack tb names types s`;;

let HT_OUTER_POLY = prove
 (ht_outer_poly_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_poly_site] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "space") (LABEL_TAC "stable"))) THEN
  let facts u p = USE_THEN "stable" (fun h -> USE_THEN "space" (fun sp ->
    let d = MP (SPEC u h) p in
    ASSUME_TAC (MATCH_MP HT_OD_BYTES (CONJUNCT1 d)) THEN
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_GRAPH (CONJ sp (CONJUNCT2 d))))) in
  SUBGOAL_THEN `ht_protected [(ht_visit_area stack,49152)] s s` (facts `s:x86state`) THENL
   [REWRITE_TAC[ht_protected];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:x86state` THEN DISCH_THEN (facts `t:x86state`) THEN
  ASM_REWRITE_TAC[]);;

let ht_outer_lookup_space = new_definition
 `ht_outer_lookup_space pc stack layout symbols nc <=>
    let ctx = FST layout in
    let area = ht_visit_area stack,49152 in
    ht_space layout /\ nc = ht_outer_names layout /\
    nonoverlapping (word pc,3400) (word_sub stack (word 8),8) /\
    nonoverlapping (word(pc+2197),300) area /\
    nonoverlapping (word pc,3400) area /\
    nonoverlapping (stack,8) area /\
    nonoverlapping (word_add ctx (word 32),8) area /\
    nonoverlapping (word_add ctx (word 128),8) area /\
    nonoverlapping (word_add ctx (word 368),8) area /\
    nonoverlapping (symbols,8*SUC nc) area /\
    ALL (nonoverlapping area) (ht_regions layout)`;;

let ht_outer_lookup_data = new_definition
 `ht_outer_lookup_data pc stack ra layout symbols nc tb env tys tms names types nodes s <=>
    let ctx = FST layout in
    bytes_loaded s (word pc) ht_opaquegate_mc /\
    ht_sg_stores layout tys tms names types nodes s /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = symbols /\
    ht_od_table symbols nc env tms s`;;

let ht_outer_lookup_stable_spec =
 `!pc stack ra layout symbols nc tb env tys tms names types nodes s t.
    ht_outer_lookup_space pc stack layout symbols nc /\
    ht_outer_lookup_data pc stack ra layout symbols nc tb env tys tms names types nodes s /\
    ht_protected [(ht_visit_area stack,49152)] s t ==>
    ht_outer_lookup_data pc stack ra layout symbols nc tb env tys tms names types nodes t`;;

let HT_OUTER_LOOKUP_STABLE = prove
 (ht_outer_lookup_stable_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_lookup_space;ht_outer_lookup_data;
     LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = `nc:num`
     then SUBST_ALL_TAC h else failwith "capacity") THEN
  let w = `[(ht_visit_area stack,49152)]` and s = `s:x86state` in
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[ALL;fst HT_OG_EXEC;ht_input;GSYM bytes_loaded];
    MATCH_MP_TAC HT_SG_STABLE THEN MAP_EVERY EXISTS_TAC [`ht_visit_area stack`;`49152`;s] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC s THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC w THEN ASM_REWRITE_TAC[ALL]] THEN
  W(fun (_,goal) ->
    let a = rand(rand(rand(rator(lhs goal)))) in
    MP_TAC(SPECL [a;w;s;`t:x86state`] HT_OUTER_WORD)) THEN ASM_REWRITE_TAC[ALL]);;

let ht_outer_lookup_spec =
 `!pc stack ra layout symbols nc tb env tys tms names types nodes s.
    ht_outer_lookup_space pc stack layout symbols nc /\
    read RBX s = FST layout /\
    ht_outer_lookup_data pc stack ra layout symbols nc tb env tys tms names types nodes s ==>
    ht_od_site pc stack ra (FST layout) symbols nc tb env tms names types nodes s`;;

let HT_OUTER_LOOKUP = prove
 (ht_outer_lookup_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_od_site] THEN DISCH_THEN (fun h ->
    let space = CONJUNCT1 h and data = CONJUNCT2(CONJUNCT2 h) in
    let props = REWRITE_RULE[ht_outer_lookup_space;LET_DEF;LET_END_DEF] space in
    let facts = REWRITE_RULE[ht_outer_lookup_data;LET_DEF;LET_END_DEF] data in
    let stores = CONJ (CONJUNCT1 props) (CONJUNCT1(CONJUNCT2 facts)) in
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_NAMES stores) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP HT_SG_TABLES stores)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 h)) THEN
    LABEL_TAC "space" space THEN LABEL_TAC "data" data THEN
    STRIP_ASSUME_TAC props) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:x86state` THEN REWRITE_TAC[ht_visit_post] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (fun p -> USE_THEN "space" (fun sp ->
    USE_THEN "data" (fun d ->
      let saved = MATCH_MP HT_OUTER_LOOKUP_STABLE (CONJ sp (CONJ d p)) in
      let facts = REWRITE_RULE[ht_outer_lookup_data;LET_DEF;LET_END_DEF] saved in
      let stores = CONJ (CONJUNCT1(CONJUNCT2 facts)) (CONJUNCT1(funpow 2 CONJUNCT2 facts)) in
      STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_GRAPH
        (CONJ (CONJUNCT1(REWRITE_RULE[ht_outer_lookup_space;LET_DEF;LET_END_DEF] sp)) stores)) THEN
      STRIP_ASSUME_TAC facts THEN LABEL_TAC "saved" saved)))) THEN
  REWRITE_TAC[ht_od_data] THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = `nc:num`
     then SUBST_ALL_TAC h else failwith "capacity") THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_POLY THEN
  MAP_EVERY EXISTS_TAC [mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `nodes:num->term->bool`] THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_THEN (fun p -> USE_THEN "space" (fun sp ->
    USE_THEN "saved" (fun d ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_lookup_data;LET_DEF;LET_END_DEF]
        (MATCH_MP HT_OUTER_LOOKUP_STABLE (CONJ sp (CONJ d p))))))) THEN ASM_REWRITE_TAC[]);;
