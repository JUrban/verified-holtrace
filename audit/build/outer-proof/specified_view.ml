(* The identity of each dictionary survives every permitted use of
   scratch. In particular the archived term retains the same root. *)
needs "../outer-proof/specified_goal.ml";;

let ht_sg_stores = new_definition
 `ht_sg_stores (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots)
       us vs names types nodes s <=>
    ht_names_store names ctx nb nc nh s /\
    ht_types_store names types us ctx tybase tc th tb tymax s /\
    ht_terms_store names types nodes vs ctx base cap heads mb slots s`;;

let HT_SG_STORES = prove
 (`!layout us vs s. ht_decls layout us vs s ==>
     ?names types nodes. ht_sg_stores layout us vs names types nodes s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_decls;ht_sg_stores]);;

let HT_SG_STABLE = prove
 (`!layout us vs names types nodes a n s t.
    ht_sg_stores layout us vs names types nodes s /\ ht_protected [(a,n)] s t /\
    ALL (nonoverlapping (a,n)) (ht_regions layout) ==>
    ht_sg_stores layout us vs names types nodes t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_sg_stores;ht_regions;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC HT_KEEP_TERMS ORELSE MATCH_MP_TAC HT_KEEP_NAMES ORELSE
   MATCH_MP_TAC HT_KEEP_TYPES) THEN
  MAP_EVERY EXISTS_TAC [`[(a:int64,n:num)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_name_regions;ht_type_regions;ht_term_regions;ALLPAIRS;ALL] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_SG_TABLES = prove
 (`!layout us vs names types nodes s.
    ht_space layout /\ ht_sg_stores layout us vs names types nodes s ==>
    LENGTH vs < 2 EXP 64 /\
    (?slots raw. read (memory :> bytes64 (word_add (FST layout) (word 120))) s = slots /\
       ht_entries (ht_reference types nodes) vs raw /\ ht_arena slots raw s) /\
    (?nb tb mb. read (memory :> bytes64 (FST layout)) s = nb /\
       read (memory :> bytes64 (word_add (FST layout) (word 32))) s = tb /\
       read (memory :> bytes64 (word_add (FST layout) (word 64))) s = mb /\
       ht_goal_graph nb tb mb names types nodes s)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_sg_stores;ht_names_store;ht_types_store;ht_terms_store;
      ht_name_fields;ht_type_fields;ht_term_fields;ht_dictionary;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_entries] o
       check (fun th -> can (term_match [] `ht_entries (ht_reference types nodes) vs tms`) (concl th))) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[UNWIND_THM1;UNWIND_THM2;RIGHT_EXISTS_AND_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `tms:int64 list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_goal_graph] THEN
  ASSUM_LIST (MAP_EVERY ASSUME_TAC o mapfilter (MATCH_MP HT_STORAGE_READS)) THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`ks:int64 list`;`ts:int64 list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_SG_GRAPH = prove
 (`!layout us vs names types nodes s.
    ht_space layout /\ ht_sg_stores layout us vs names types nodes s ==>
    ht_ex_graph (FST layout) names types nodes s`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_SG_TABLES) THEN
  MATCH_MP_TAC HT_EX_GRAPH THEN ASM_MESON_TAC[]);;

let ht_sg_place = new_definition
 `ht_sg_place pc stack layout ptr ws <=>
    ht_space layout /\
    ALL (nonoverlapping (ht_visit_area stack,3145728)) (ht_regions layout) /\
    nonoverlapping (word pc,316) (ht_visit_area stack,3145728) /\
    ht_sg_clear (FST layout) ptr ws [(ht_visit_area stack,3145728)] /\
    LENGTH ws < 2 EXP 64`;;

let ht_sg_view = new_definition
 `ht_sg_view pc stack ctx ptr ws tms s <=>
    LENGTH tms < 2 EXP 64 /\ ht_sg_goal ctx ptr ws s /\
    ?slots raw names types nodes.
      read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
      ht_entries (ht_reference types nodes) tms raw /\ ht_arena slots raw s /\
      (!p packed. ht_reference types nodes p packed ==> nodes (val(word_ushr packed 32)) p) /\
      ht_ex_site pc ctx stack ptr ws names types nodes s`;;

let ht_sg_view_spec =
 `!pc stack layout ptr ws tms tys s.
    ht_sg_place pc stack layout ptr ws /\
    bytes_loaded s (word pc) ht_expect_mc /\
    ht_sg_goal (FST layout) ptr ws s /\ ht_decls layout tys tms s
    ==> ht_sg_view pc stack (FST layout) ptr ws tms s`;;

let HT_SG_VIEW = prove
 (ht_sg_view_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sg_place;ht_sg_view] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SG_STORES) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM(fun h ->
    STRIP_ASSUME_TAC (MATCH_MP HT_SG_TABLES (CONJ th h)))) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`slots:int64`;`raw:int64 list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[ht_ex_site] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_GOAL_ROOT THEN
    MAP_EVERY EXISTS_TAC [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`s:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`[(ht_visit_area stack,3145728)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALL;fst HT_EXPECT_EXEC;ht_input;GSYM bytes_loaded];
    MATCH_MP_TAC HT_SG_GRAPH THEN MAP_EVERY EXISTS_TAC [`tys:type list`;`tms:term list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SG_STABLE THEN
    MAP_EVERY EXISTS_TAC [`ht_visit_area stack`;`3145728`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g ->
      ACCEPT_TAC (last (CONJUNCTS (REWRITE_RULE[ht_sg_goal]
        (MATCH_MP HT_SG_KEEP (CONJ th (CONJ h g)))))))))]);;

let HT_SG_VIEW_MEMORY = prove
 (`!pc stack ctx ptr ws tms s t. read memory t = read memory s /\
    ht_sg_view pc stack ctx ptr ws tms s ==> ht_sg_view pc stack ctx ptr ws tms t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sg_view] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_SG_KEEP THEN MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ht_protected;ht_sg_clear;ALL;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`slots:int64`;`raw:int64 list`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_arena;ht_ex_site;ht_protected;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_arena;ht_ex_site;ht_protected;READ_COMPONENT_COMPOSE]);;
