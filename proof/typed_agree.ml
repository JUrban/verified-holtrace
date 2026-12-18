(* The projection cache and the operator directory each retain types
   from earlier records. Recover both sets of IDs in the same graph by
   reading the current dictionary. No agreement of ghost maps is assumed. *)
needs "../../proof/typed_memory.ml";;
needs "../outer-proof/project_cache.ml";;

let ht_td_mirror = new_definition
 `ht_td_mirror key (f:num->A->bool) g <=>
    !i x. f i x ==> ?k:int64. key f k x /\ (key g k x ==> g i x)`;;

let HT_TD_KEY_AGREE = prove
 (`!hash ks js base s. ht_storage hash ks base s /\ ht_storage hash js base s /\
    LENGTH ks = LENGTH js ==> !i k. MEM (i,k) (ht_records ks) ==> MEM (i,k) (ht_records js)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_RECORD_BOUND) THEN
  MP_TAC (SPECL [`js:int64 list`;`i:num`] HT_RECORD_EXISTS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `k:int64 = k'` SUBST1_TAC THENL [ALL_TAC;ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `read (memory :> bytes64 (word_add base (word(16*i)))) s` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV;ALL_TAC] THEN
  MATCH_MP_TAC HT_RECORD_READ THENL
   [EXISTS_TAC `ks:int64 list`;EXISTS_TAC `js:int64 list`] THEN
  EXISTS_TAC `hash:int64->num` THEN ASM_REWRITE_TAC[]);;

let HT_TD_MIRROR = prove
 (`!key hash cap base tbl bins ks js s f g.
    ht_codec key /\ ht_graph key (f:num->A->bool) ks /\ ht_graph key g js /\
    ht_dictionary hash cap base tbl bins ks s /\ ht_dictionary hash cap base tbl bins js s /\
    cap < 2 EXP 31 /\ word(LENGTH ks):int64 = word(LENGTH js)
    ==> ht_td_mirror key f g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_dictionary] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ks:int64 list) = LENGTH(js:int64 list)` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o AP_TERM `val:int64->num`) THEN
    SUBGOAL_THEN `LENGTH(ks:int64 list) < 2 EXP 64 /\ LENGTH(js:int64 list) < 2 EXP 64`
      STRIP_ASSUME_TAC THENL
     [MP_TAC(ARITH_RULE `2 EXP 31 < 2 EXP 64`) THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]];ALL_TAC] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TD_KEY_AGREE
      (CONJ h (CONJ k (ASSUME `LENGTH(ks:int64 list) = LENGTH(js:int64 list)`)))))) THEN
  REWRITE_TAC[ht_td_mirror] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_THEN `ht_graph key (f:num->A->bool) ks`
    (MP_TAC o SPECL [`i:num`;`x:A`] o last o CONJUNCTS o REWRITE_RULE[ht_graph]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `k:int64` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun q -> FIRST_ASSUM (fun r ->
    ONCE_REWRITE_TAC[MATCH_MP HT_GRAPH_KEY (CONJ h (CONJ q r))]))) THEN
  ASM_MESON_TAC[]);;

let HT_TD_NAME_EXTEND = prove
 (`!f g. ht_td_mirror ht_namekey f g ==> !x i. f i x ==> g i x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_mirror] THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_namekey;NOT_CONS_NIL;CONS_11] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_namekey`)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ht_namekey;CONS_11] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_suffix]) THEN ASM_MESON_TAC[ht_suffix]);;

let HT_TD_TYPE_EXTEND = prove
 (`!names f g. ht_td_mirror (ht_tykey names) f g ==> !x i. f i x ==> g i x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_mirror] THEN DISCH_TAC THEN
  MATCH_MP_TAC type_INDUCT THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tykey;ht_tyshape] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_tykey`)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ht_tykey;ht_tyshape] THEN
  FIRST_ASSUM (fun h ->
    let c,args = strip_comb(rhs(concl h)) in
    if c = `ht_pack` then MAP_EVERY EXISTS_TAC args else failwith "pack") THEN
  ASM_SIMP_TAC[]);;

let HT_TD_NAMES_AGREE = prove
 (`!f g ctx nb nc nh s. nc < 2 EXP 31 /\
    ht_names_store f ctx nb nc nh s /\ ht_names_store g ctx nb nc nh s ==> f = g`,
  SUBGOAL_THEN `!f g ctx nb nc nh s. nc < 2 EXP 31 /\
    ht_names_store f ctx nb nc nh s /\ ht_names_store g ctx nb nc nh s ==> !x i. f i x ==> g i x`
   ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ht_names_store;ht_name_fields] THEN STRIP_TAC THEN
    MATCH_MP_TAC HT_TD_NAME_EXTEND THEN MATCH_MP_TAC HT_TD_MIRROR THEN
    MAP_EVERY EXISTS_TAC [`ht_hash nc`;`nc:num`;`nb:int64`;`nh:int64`;`2 EXP 24`;
      `ns:int64 list`;`ns':int64 list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_NAME_CODEC] THEN ASM_MESON_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]]);;

let HT_TD_TYPES_AGREE = prove
 (`!names f g us vs ctx tybase tc th tb tymax s. tc < 2 EXP 31 /\ ht_codes names /\
    ht_types_store names f us ctx tybase tc th tb tymax s /\
    ht_types_store names g vs ctx tybase tc th tb tymax s ==> !x i. f i x ==> g i x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_types_store;ht_type_fields] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_TD_TYPE_EXTEND THEN EXISTS_TAC `names:num->string->bool` THEN
  MATCH_MP_TAC HT_TD_MIRROR THEN
  MAP_EVERY EXISTS_TAC [`ht_hash tc`;`tc:num`;`tybase:int64`;`th:int64`;`2 EXP 24`;
    `ks:int64 list`;`ks':int64 list`;`s:x86state`] THEN
  ASM_SIMP_TAC[HT_TY_CODEC] THEN ASM_MESON_TAC[]);;

let HT_TD_AGREE = prove
 (`!layout prior old us vs target aux s.
    ht_space layout /\ ht_known prior old layout us vs s /\ ht_known target aux layout us vs s
    ==> ht_known (\i x. prior i x \/ target i x) old layout us vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_known] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `names':num->string->bool = names` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC HT_TD_NAMES_AGREE THEN
    MAP_EVERY EXISTS_TAC [`ctx:int64`;`nb:int64`;`nc:num`;`nh:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_codes (names:num->string->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_names_store]) THEN
    ASM_MESON_TAC[ht_graph];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types':num->type->bool`;`types:num->type->bool`;
      `us:type list`;`us:type list`;`ctx:int64`;`tybase:int64`;`tc:num`;`th:int64`;`tb:int64`;
      `tymax:num`;`s:x86state`] HT_TD_TYPES_AGREE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_TD_DIRECTORY_EXTEND = prove
 (`!ctx ds tms prior rs p q pin pins mark cap s types ext.
    ht_aw_live ctx ds tms prior rs p q pin pins mark cap s /\
    (!i x. prior i x ==> types i x) /\ (!i x. ht_slot tms i x ==> ht_slot ext i x) ==>
    ht_aw_live ctx ds ext types rs p q pin pins mark cap s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_aw_live;ht_ck_tables;ht_b_directory] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_B_CATALOG_MONO THEN EXISTS_TAC `prior:num->type->bool`;
    MATCH_MP_TAC HT_BIJ_EXTEND THEN MAP_EVERY EXISTS_TAC
      [`rs:(int64#num)list`;`prior:num->type->bool`;`tms:term list`]] THEN ASM_REWRITE_TAC[]);;

let HT_TD_DIRECTORY_LINK = prove
 (`!pool layout ds tys tms prior rs p q pin pins mark cap s aux.
    ht_space layout /\ ht_linked pool layout tys tms s /\ ht_known prior aux layout tys tms s /\
    ht_aw_live (FST layout) ds tms prior rs p q pin pins mark cap s ==>
    ?types old.
      ht_known types old layout tys tms s /\
      ht_aw_live (FST layout) ds tms types rs p q pin pins mark cap s /\
      (?prev. ht_projection pool prev old s /\ (!i x. prev i x ==> types i x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_linked] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `prev:num->type->bool` (X_CHOOSE_THEN `old:num->term->bool` STRIP_ASSUME_TAC))
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`\i x. (prev:num->type->bool) i x \/ prior i x`;
                        `old:num->term->bool`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_AGREE THEN EXISTS_TAC `aux:num->term->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_DIRECTORY_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`tms:term list`;`prior:num->type->bool`] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    EXISTS_TAC `prev:num->type->bool` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let HT_TD_RELINK = prove
 (`!pool layout tys tms types old s t writes.
    ht_known types old layout tys tms t /\
    (?prev. ht_projection pool prev old s /\ (!i x. prev i x ==> types i x)) /\
    ht_protected writes s t /\ ALLPAIRS nonoverlapping (ht_projection_regions pool) writes ==>
    ht_linked pool layout tys tms t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_linked] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`prev:num->type->bool`;`old:num->term->bool`] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `!layout. ht_known types old layout tys tms t ==>
                          ht_known prev old layout tys tms t` MATCH_MP_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM;ht_known] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]];
    MATCH_MP_TAC HT_PROJECTION_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`writes:(int64#num)list`] THEN
    ASM_REWRITE_TAC[]]);;
