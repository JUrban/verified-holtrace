(* The c lookup passes a concrete type ID to the scheme matcher.
   Recover both it and the exact name suffix from the decoded index. *)
needs "../../proof/typed_croute.ml";;

let HT_TC_SUFFIX = prove
 (`!ds tys tms bs i ys ty.
    ht_signature ds /\ ALL (ht_type_ok (ht_arity ds)) tys /\
    ht_decode_slot (LENGTH tys) (MAP val (bs:byte list)) = SOME(i,MAP val (ys:byte list)) /\
    ht_slot tys i ty /\ ht_bu_ok ds ys ty ==>
    !tm. ht_read_qualified (word 99) tys tms (MAP val bs) = SOME tm ==>
         ht_td_constant ds tys tms (MAP val bs) tm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_DECODE_SLOT;ht_bu_ok] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_ABS_SLOT (CONJ h k)))) THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_TD_CONSTANT THEN
  MAP_EVERY EXISTS_TAC [`name:string`;`ty:type`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (ASSUME_TAC o GEN_REWRITE_RULE I [GSYM HT_READ_INDEX]) THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [HT_READ_QUALIFIED]) THEN
  ASM_REWRITE_TAC[HT_QUALIFY_TAGS;ht_const;option_INJ;PAIR_EQ;
    GSYM CONJ_ASSOC] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `name':string = name` SUBST1_TAC THENL [ASM_MESON_TAC[option_INJ];REFL_TAC]);;

let ht_tc_slot_spec =
 `!layout prior old tys tms i ty s.
    ht_space layout /\ ht_known prior old layout tys tms s /\ ht_slot tys i ty ==>
    ?slots id names types nodes.
      ht_sg_stores layout tys tms names types nodes s /\
      (!j pat. prior j pat ==> types j pat) /\
      read (memory :> bytes64 (word_add (FST layout) (word 96))) s = slots /\
      read (memory :> bytes64 (ht_cell slots i)) s = id /\
      types (val id) ty`;;

let HT_TC_SLOT = prove
 (ht_tc_slot_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known;ht_space;ht_sg_stores;FST] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun def ->
    FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL def))) THEN STRIP_TAC)
    [ht_types_store;ht_type_fields;ht_dictionary] THEN
  SUBGOAL_THEN `ht_type_slot types ty (read (memory :> bytes64 (ht_cell tb i)) s)`
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o REWRITE_RULE[ht_type_slot]) THENL
   [REWRITE_TAC[ht_cell] THEN MATCH_MP_TAC HT_SLOT_READ THEN
    MAP_EVERY EXISTS_TAC [`tys:type list`;`tys':int64 list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `j < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
      ASSUME_TAC(CONJUNCT2(MATCH_MP HT_GRAPH_BOUND (CONJ h k))))) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`tb:int64`;`word j:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]);;

let ht_tc_poly_spec =
 `!pc stack layout tys tms names types nodes tb s.
    nonoverlapping (word(pc+41),300) (ht_visit_area stack,3145728) /\
    ht_space layout /\
    (!t. ht_protected [(ht_visit_area stack,3145728)] s t ==>
         bytes_loaded t (word pc) ht_bijuse_mc /\
         ht_sg_stores layout tys tms names types nodes t /\
         read (memory :> bytes64 (word_add (FST layout) (word 32))) t = tb) ==>
    ht_poly_site (pc+41) stack tb names types s`;;

let HT_TC_POLY = prove
 (ht_tc_poly_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_poly_site] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "space") (LABEL_TAC "stable"))) THEN
  let facts u p = USE_THEN "stable" (fun h -> USE_THEN "space" (fun sp ->
    let d = MP (SPEC u h) p in
    ASSUME_TAC (MATCH_MP HT_BU_SCHEME_BYTES (CONJUNCT1 d)) THEN
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_GRAPH (CONJ sp (CONJUNCT2 d))))) in
  SUBGOAL_THEN `ht_protected [(ht_visit_area stack,3145728)] s s` (facts `s:x86state`) THENL
   [REWRITE_TAC[ht_protected];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:x86state` THEN DISCH_THEN (facts `t:x86state`) THEN
  ASM_REWRITE_TAC[]);;

let ht_tc_live_spec =
 `!pc stack ctx layout tys tms names types nodes s ra.
    ht_space layout /\ ctx = FST layout /\
    nonoverlapping (word pc,396) (ht_visit_area stack,3145728) /\
    nonoverlapping (word_add ctx (word 32),8) (ht_visit_area stack,3145728) /\
    ALL (nonoverlapping (ht_visit_area stack,3145728)) (ht_regions layout) /\
    bytes_loaded s (word pc) ht_bijuse_mc /\ read RBX s = ctx /\
    read (memory :> bytes64 stack) s = ra /\
    ht_sg_stores layout tys tms names types nodes s ==>
    ?tb. ht_bu_live pc ctx stack ra tb names types s`;;

let HT_TC_LIVE = prove
 (ht_tc_live_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_SG_TABLES (CONJ (CONJUNCT1 h) (last(CONJUNCTS h)))) THEN
    STRIP_ASSUME_TAC h) THEN
  EXISTS_TAC `tb:int64` THEN REWRITE_TAC[ht_bu_live] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TC_POLY THEN
  MAP_EVERY EXISTS_TAC [mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `nodes:num->term->bool`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[WORD_ADD;ht_visit_area] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_visit_area]) THEN
    NONOVERLAPPING_TAC;ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;
    MATCH_MP_TAC HT_SG_STABLE THEN MAP_EVERY EXISTS_TAC [`ht_visit_area stack`;`3145728`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_WORD_FRAME] THEN
  MAP_EVERY EXISTS_TAC [`[(ht_visit_area stack,3145728)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL;fst HT_BIJUSE_EXEC] THEN ASM_MESON_TAC[]);;
