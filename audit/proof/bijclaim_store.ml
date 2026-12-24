(* Discharge graph and slot reads using the very same dictionaries
   and slot tables as the import, type and term scanners. *)
needs "../../proof/bijclaim_run.ml";;
needs "../outer-proof/decl_footprint.ml";;

let HT_BJ_GRAPH = prove
 (`!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots names types nodes us vs s.
    ht_space (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) /\
    ht_live_graph names types nodes (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us vs s
    ==> ht_ba_graph ctx nb tybase base names types nodes s /\
        (!i x. ht_slot vs i x ==> nodes (val(word_ushr (ht_bj_tm ctx i s) 32)) x)`,
  REWRITE_TAC[ht_space;ht_live_graph;ht_names_store;ht_types_store;ht_terms_store;
      ht_name_fields;ht_type_fields;ht_term_fields;ht_dictionary] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_goal_graph nb tybase base names types nodes s` ASSUME_TAC THENL
   [REWRITE_TAC[ht_goal_graph] THEN
    ASSUM_LIST (MAP_EVERY ASSUME_TAC o mapfilter (MATCH_MP HT_STORAGE_READS)) THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`ks:int64 list`;`ts:int64 list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_ba_graph;ht_bj_tm] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_GOAL_ROOT THEN
  MAP_EVERY EXISTS_TAC [`nb:int64`;`tybase:int64`;`base:int64`;
    `names:num->string->bool`;`types:num->type->bool`;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SLOT_READ THEN
  MAP_EVERY EXISTS_TAC [`vs:term list`;`tms:int64 list`] THEN ASM_REWRITE_TAC[]);;

let HT_BJ_VIEW = prove
 (`!layout names types nodes us vs stack s.
    ht_space layout /\ ht_live_graph names types nodes layout us vs s /\
    ALLPAIRS nonoverlapping (ht_regions layout) [(word_sub stack (word 40),40)] ==>
    ?nb tb mb.
      ht_ba_graph (FST layout) nb tb mb names types nodes s /\
      (!i x. ht_slot vs i x ==> nodes (val(word_ushr (ht_bj_tm (FST layout) i s) 32)) x) /\
      (!t. ht_bc_frame stack s t ==> ht_ba_graph (FST layout) nb tb mb names types nodes t)`,
  REWRITE_TAC[FORALL_PAIR_THM;FST] THEN MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`nb:int64`;`tybase:int64`;`base:int64`] THEN
  MP_TAC(SPEC_ALL HT_BJ_GRAPH) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_bc_frame] THEN STRIP_TAC THEN
  MATCH_MP_TAC(DISCH_ALL(CONJUNCT1(UNDISCH(INST [`t:x86state`,`s:x86state`]
    (SPEC_ALL HT_BJ_GRAPH))))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FRAME THEN
  MAP_EVERY EXISTS_TAC [mk_comb(`ht_regions`,ht_layout_tm);`[(word_sub stack (word 40):int64,40)]`;
    `s:x86state`] THEN ASM_REWRITE_TAC[HT_LIVE_GRAPH_FOOTPRINT]);;

let HT_BJ_PAIR = prove
 (`!rs prior types vs q n k a b params pred t.
    (!i x. prior i x ==> types i x) /\
    ht_bij_row rs prior vs q (HSubset n k a b params pred) t ==>
    ht_bc_row rs types q a (Fun (domain (typeof pred)) (ht_tyapp k (MAP Tyvar params))) t /\
    ht_bc_row rs types (word_add q (word 32)) b (Fun (ht_tyapp k (MAP Tyvar params)) (domain (typeof pred))) t`,
  REWRITE_TAC[ht_bc_row;ht_ba_name;ht_bij_row;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
     ARITH_RULE `32+8=40 /\ 32+24=56`] THEN SIMP_TAC[]);;

let ht_bj_space = new_definition
 `ht_bj_space pc stack layout rs <=>
    ht_space layout /\ ALLPAIRS nonoverlapping (ht_regions layout) [(word_sub stack (word 40),40)] /\
    ALLPAIRS nonoverlapping (CONS (word pc,651) (CONS (stack,8) rs)) [(word_sub stack (word 40),40)]`;;

let HT_BJ_CLEAR = prove
 (`!pc stack layout rs. ht_bj_space pc stack layout rs ==>
    nonoverlapping (word((pc+236)+132),283) (word_sub stack (word 40),40)`,
  REWRITE_TAC[ht_bj_space;ALLPAIRS;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_BJ_LEN = prove
 (`LENGTH ht_bijclaim_mc = 651`,
  REWRITE_TAC[ht_bijclaim_mc;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_BJ_BYTES = prove
 (`!s pc. bytes_loaded s (word pc) ht_bijclaim_mc ==>
    bytes_loaded s (word((pc+236)+132)) ht_bijcore_mc /\
    ht_input s (word(pc+234)) [word 97] /\ ht_input s (word(pc+235)) [word 114]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BW_CORE_BYTES o MATCH_MP HT_BJ_LAW) THEN
  ASM_SIMP_TAC[ht_input;GSYM bytes_loaded;HT_BJ_A;HT_BJ_R]);;

let ht_bj_ready_spec =
 `!pc stack ra layout rs q n k a b params pred prior names types nodes us vs s.
    ht_bj_space pc stack layout rs /\ ht_live_graph names types nodes layout us vs s /\
    (!i x. prior i x ==> types i x) /\ ht_bij_row rs prior vs q (HSubset n k a b params pred) s /\
    bytes_loaded s (word pc) ht_bijclaim_mc /\ read RBX s = FST layout /\
    read (memory :> bytes64 stack) s = ra ==>
    ?nb tb mb.
      ht_bj_ready pc stack ra (FST layout) nb tb mb names types nodes q rs a b
        (ht_tyapp k (MAP Tyvar params)) (domain (typeof pred)) pred s /\
      (!i x. ht_slot vs i x ==> nodes (val(word_ushr (ht_bj_tm (FST layout) i s) 32)) x)`;;

let HT_BJ_READY = prove
 (ht_bj_ready_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BJ_CLEAR) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bj_space;ALLPAIRS] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_bj_space`)) THEN
  MP_TAC(SPEC_ALL HT_BJ_VIEW) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`nb:int64`;`tb:int64`;`mb:int64`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ba_graph]) THEN
  SUBGOAL_THEN (vsubst [ht_at_ctx,`ctx:int64`] `ht_bj_saved ctx nodes q (pred:term) s`) ASSUME_TAC THENL
   [REWRITE_TAC[ht_bj_saved] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_bij_row]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_bj_ready;ht_bc_site] THEN
  CONJ_TAC THEN (X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_bc_frame] (ASSUME `ht_bc_frame stack s t`)) THEN
  MP_TAC(INST [`t:x86state`,`s:x86state`] (SPEC_ALL HT_BJ_BYTES)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC
      [`[(word_sub stack (word 40):int64,40)]`;`s:x86state`] THEN ASM_REWRITE_TAC[HT_BJ_LEN];STRIP_TAC] THEN
  MP_TAC(SPEC_ALL HT_BJ_PAIR) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FRAME THEN
    MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`[(word_sub stack (word 40):int64,40)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_BIJ_ROW_FOOTPRINT];STRIP_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_WORD_FRAME THEN
  MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 40):int64,40)]`;`s:x86state`] THEN ASM_REWRITE_TAC[]));;
