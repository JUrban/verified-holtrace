(* Retain the actual projected keys and codes over a scratch update.
   The existential cache invariant alone permits other representatives. *)
needs "../outer-proof/inst_publish.ml";;
needs "../outer-proof/svalidator.ml";;

let ht_si_project_keep_spec =
 `!p cap base tbl masks cache wire limit old prior ts nodes ks s t writes.
    ht_project_live p cap base tbl masks cache wire old prior ts nodes ks (LENGTH ts) s /\
    LENGTH ts <= limit /\ ht_key_reads ts wire t /\
    ht_protected writes s t /\
    ALLPAIRS nonoverlapping (ht_projection_regions (p,cap,base,tbl,masks,cache,wire,limit)) writes
    ==> ht_project_live p cap base tbl masks cache wire old prior ts nodes ks (LENGTH ts) t`;;

let HT_SI_PROJECT_KEEP = prove
 (ht_si_project_keep_spec,
  REWRITE_TAC[ht_projection_regions;ALLPAIRS;ht_project_live;ht_mstore] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;`p:int64`;`72`]
      HT_PROTECTED_WORDS) THEN
  ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN (fun th ->
    MAP_EVERY (fun n -> ASSUME_TAC (CONV_RULE NUM_REDUCE_CONV
      (REWRITE_RULE[WORD_ADD_0] (SPEC (mk_small_numeral n) th)))) [0;8;16;24;32;40;48;56]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;`cache:int64`;`limit:num`]
      HT_PROTECTED_IDS) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ht_cache old nodes cache (LENGTH(ts:int64 list)) s` THEN
    REWRITE_TAC[ht_cache] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `i:num` o check (fun th -> vfree_in `limit:num` (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]];
    MATCH_MP_TAC HT_KEEP_DICTIONARY THEN EXISTS_TAC `s:x86state` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;`masks:int64`;`cap:num`]
      HT_PROTECTED_IDS) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ht_mmasks old nodes (LENGTH(ks:int64 list)) masks s` THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dictionary] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_dictionary`)) THEN
    REWRITE_TAC[ht_mmasks] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `i:num` o check (fun th -> vfree_in `cap:num` (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]]]);;


let HT_SI_STORAGE = prove
 (`!hash cap base tbl ks s t writes.
    ht_dictionary hash cap base tbl (2 EXP 28) ks s /\
    ht_protected writes s t /\ ALL (nonoverlapping (base,16*cap)) writes /\
    ALL (nonoverlapping (tbl,8*(2 EXP 28))) writes ==>
    ht_key_reads ks base t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`hash:int64->num`;`cap:num`;`base:int64`;`tbl:int64`;`ks:int64 list`;
                `s:x86state`;`t:x86state`] HT_KEEP_DICTIONARY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_dictionary] THEN MESON_TAC[HT_STORAGE_READS]]);;

let ht_si_decl_keep_spec =
 `!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots names types named ns ks ts tys tms s t writes.
    ht_dictionary (ht_hash nc) nc nb nh (2 EXP 28) ns s /\
    ht_dictionary (ht_hash tc) tc tybase th (2 EXP 28) ks s /\
    ht_dictionary (ht_term_hash cap) cap base heads (2 EXP 28) ts s /\
    ht_type_fields ctx tybase tc th tb tymax (LENGTH ks) (LENGTH(tys:int64 list)) s /\
    ht_term_fields ctx base cap heads mb slots (LENGTH ts) (LENGTH tms) s /\
    LENGTH tms <= slots /\ ht_arena mb tms s /\
    ht_graph ht_namekey names ns /\ ht_graph (ht_tykey names) types ks /\ ht_dag names types named ts /\
    tc < 2 EXP 31 /\ cap < 2 EXP 31 /\
    ht_known_clear (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) writes /\
    ht_protected writes s t ==>
    read (memory :> bytes64 (word_add ctx (word 32))) t = tybase /\
    read (memory :> bytes64 (word_add ctx (word 64))) t = base /\
    read (memory :> bytes64 (word_add ctx (word 120))) t = mb /\
    ht_goal_graph nb tybase base names types named t /\
    ht_key_reads ts base t /\ ht_arena mb tms t`;;

let HT_SI_DECL_KEEP = prove
 (ht_si_decl_keep_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_known_clear;ht_name_regions;ht_type_regions;
    ht_term_regions;ALLPAIRS] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ctx:int64`;`tybase:int64`;`tc:num`;`th:int64`;`tb:int64`;`tymax:num`;
      `LENGTH(ks:int64 list)`;`LENGTH(tys:int64 list)`;`s:x86state`;`t:x86state`] HT_KEEP_TYPE_FIELDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_type_fields])] THEN
  MP_TAC(SPECL [`ctx:int64`;`base:int64`;`cap:num`;`heads:int64`;`mb:int64`;`slots:num`;
      `LENGTH(ts:int64 list)`;`LENGTH(tms:int64 list)`;`s:x86state`;`t:x86state`] HT_KEEP_TERM_FIELDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_term_fields])] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_goal_graph] THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`ks:int64 list`;`ts:int64 list`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ht_dictionary;LET_TRANS];ASM_MESON_TAC[ht_dictionary;LET_TRANS];
      ASM_MESON_TAC[HT_SI_STORAGE];ASM_MESON_TAC[HT_SI_STORAGE];ASM_MESON_TAC[HT_SI_STORAGE]];
    ASM_MESON_TAC[HT_SI_STORAGE];
    MATCH_MP_TAC HT_KEEP_ARENA THEN MAP_EVERY EXISTS_TAC [`slots:num`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

let ht_si_data = new_definition
 `ht_si_data ctx slots cache wire base masks nodes named types tms ws nb tb names ts ks cap tbl s <=>
    read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = wire /\
    read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
    LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types named) tms ws /\ ht_arena slots ws s /\
    ht_goal_graph nb tb wire names types named s /\ ht_dag names types named ts /\
    ht_project_live (word_add ctx (word 216)) cap base tbl masks cache wire named types ts nodes ks
       (LENGTH ts) s /\ cap < 2 EXP 31`;;

let HT_TI_SLOT_KEEP = prove
 (`!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots ks tys s t writes.
    ht_type_fields ctx tybase tc th tb tymax (LENGTH(ks:int64 list)) (LENGTH(tys:int64 list)) s /\
    LENGTH tys <= tymax /\ ht_arena tb tys s /\
    ht_known_clear (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) writes /\
    ht_protected writes s t ==>
    read (memory :> bytes64 (word_add ctx (word 96))) t = tb /\ ht_arena tb tys t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_known_clear;ht_name_regions;ht_type_regions;
    ht_term_regions;ALLPAIRS] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ctx:int64`;`tybase:int64`;`tc:num`;`th:int64`;`tb:int64`;`tymax:num`;
      `LENGTH(ks:int64 list)`;`LENGTH(tys:int64 list)`;`s:x86state`;`t:x86state`] HT_KEEP_TYPE_FIELDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_type_fields])] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_KEEP_ARENA THEN
  MAP_EVERY EXISTS_TAC [`tymax:num`;`s:x86state`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let ht_ti_data = new_definition
 `ht_ti_data ctx slots cache wire base masks nodes named types tms ws nb tb names ts ks cap tbl
             us tslots tws s <=>
    ht_si_data ctx slots cache wire base masks nodes named types tms ws nb tb names ts ks cap tbl s /\
    read (memory :> bytes64 (word_add ctx (word 96))) s = tslots /\
    ht_entries (ht_type_slot types) us tws /\ ht_arena tslots tws s /\ LENGTH us < 2 EXP 64`;;

let ht_ti_data_spec =
 `!layout lc lb tbl masks cache wire limit us vs s writes.
    ht_space layout /\ ht_on_wire layout wire limit /\ lc < 2 EXP 31 /\
    ht_linked (word_add (FST layout) (word 216),lc,lb,tbl,masks,cache,wire,limit) layout us vs s /\
    ht_link_clear (word_add (FST layout) (word 216),lc,lb,tbl,masks,cache,wire,limit) layout writes /\
    ht_pc_filled (FST layout) s ==>
    ?slots nodes named types ws nb tb names ts ks tslots tws.
      !t. ht_protected writes s t ==>
      ht_ti_data (FST layout) slots cache wire lb masks nodes named types vs ws nb tb names ts ks lc tbl us tslots tws t`;;

let HT_TI_DATA = prove
 (ht_ti_data_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_on_wire;ht_linked;ht_known;ht_link_clear;FST] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `wire:int64 = base` SUBST_ALL_TAC THEN
  UNDISCH_THEN `limit:num = cap` SUBST_ALL_TAC THEN
  let expand c d =
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[d] o
      check (fun th -> fst(strip_comb(concl th)) = c)) in
  expand `ht_space` ht_space THEN expand `ht_names_store` ht_names_store THEN
  expand `ht_types_store` ht_types_store THEN expand `ht_terms_store` ht_terms_store THEN
  expand `ht_term_fields` ht_term_fields THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dictionary] o
    check (fun th -> (is_comb(concl th) && fst(dest_const(fst(strip_comb(concl th)))) = "ht_dictionary" &&
       vfree_in `ts:int64 list` (concl th)))) THEN
  MP_TAC(SPECL [`word_add ctx (word 216):int64`;`lc:num`;`lb:int64`;`tbl:int64`;`masks:int64`;
    `cache:int64`;`base:int64`;`cap:num`;`prior:num->type->bool`;`old:num->term->bool`;
    `s:x86state`;`names:num->string->bool`;`types:num->type->bool`;
    `nodes:num->term->bool`;`ts:int64 list`] HT_PROJECTION_OPEN) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_STORAGE_READS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ps:num->ht_local->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[ht_project_live] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_project_live`)) THEN
  SUBGOAL_THEN `used = LENGTH(ts:int64 list)` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `ht_pc_filled ctx s` THEN ASM_REWRITE_TAC[ht_pc_filled;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    SUBGOAL_THEN `used < 2 EXP 64 /\ LENGTH(ts:int64 list) < 2 EXP 64` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT]];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(vs:term list) < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_entries] o
       check (fun th -> can (term_match [] `ht_entries (ht_reference types nodes) vs tms`) (concl th))) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:type list) < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_entries] o
       check (fun th -> can (term_match [] `ht_entries (ht_type_slot types) us tys`) (concl th))) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`mb:int64`;`ps:num->ht_local->bool`;`nodes:num->term->bool`;
      `types:num->type->bool`;`tms:int64 list`;`nb:int64`;`tybase:int64`;`names:num->string->bool`;
      `ts:int64 list`;`ks':int64 list`;`tb:int64`;`tys:int64 list`] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  MP_TAC(INST [`nodes:num->term->bool`,`named:num->term->bool`] (SPEC_ALL HT_SI_DECL_KEEP)) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPEC_ALL HT_TI_SLOT_KEEP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[ht_ti_data;ht_si_data] THEN MATCH_MP_TAC HT_SI_PROJECT_KEEP THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;`s:x86state`;`writes:(int64#num)list`] THEN ASM_REWRITE_TAC[]);;

let ht_si_data_spec =
 `!layout lc lb tbl masks cache wire limit us vs s writes.
    ht_space layout /\ ht_on_wire layout wire limit /\ lc < 2 EXP 31 /\
    ht_linked (word_add (FST layout) (word 216),lc,lb,tbl,masks,cache,wire,limit) layout us vs s /\
    ht_link_clear (word_add (FST layout) (word 216),lc,lb,tbl,masks,cache,wire,limit) layout writes /\
    ht_pc_filled (FST layout) s ==>
    ?slots nodes named types ws nb tb names ts ks.
      !t. ht_protected writes s t ==>
      ht_si_data (FST layout) slots cache wire lb masks nodes named types vs ws nb tb names ts ks lc tbl t`;;

let HT_SI_DATA = prove
 (ht_si_data_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_TI_DATA) THEN
  MAP_EVERY EXISTS_TAC [`slots:int64`;`nodes:num->ht_local->bool`;`named:num->term->bool`;
      `types:num->type->bool`;`ws:int64 list`;`nb:int64`;`tb:int64`;`names:num->string->bool`;
      `ts:int64 list`;`ks:int64 list`] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
    ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[ht_ti_data] (MATCH_MP th h))))));;
