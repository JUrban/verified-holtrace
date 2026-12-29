(* The projection step reads the named DAG of this particular driver
   invocation. Preserve exactly the maps that justified that call. *)
needs "../outer-proof/cached_validator.ml";;
needs "../outer-proof/projection_boot.ml";;

let ht_maps = new_definition
 `ht_maps (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us vs types nodes s <=>
    ?names. ht_names_store names ctx nb nc nh s /\
            ht_types_store names types us ctx tybase tc th tb tymax s /\
            ht_terms_store names types nodes vs ctx base cap heads mb slots s`;;

let HT_MAPS_KNOWN = prove
 (`!layout us vs types nodes s.
    ht_maps layout us vs types nodes s ==> ht_known types nodes layout us vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_maps;ht_known] THEN MESON_TAC[]);;

let HT_MAPS_KEEP = prove
 (`!layout us vs types nodes s t writes.
    ht_maps layout us vs types nodes s /\ ht_protected writes s t /\ ht_known_clear layout writes
    ==> ht_maps layout us vs types nodes t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_maps;ht_known_clear] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `names:num->string->bool` THEN REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC HT_KEEP_TERMS ORELSE MATCH_MP_TAC HT_KEEP_NAMES ORELSE
   MATCH_MP_TAC HT_KEEP_TYPES) THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let HT_MAPS_VIEW = prove
 (`!layout us vs types nodes s.
    ht_space layout /\ ht_maps layout us vs types nodes s /\ ht_complete (FST layout) nodes s
    ==> ht_indexed_view (FST layout) vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_maps;ht_names_store;ht_types_store;ht_terms_store;
      ht_name_fields;ht_type_fields;ht_term_fields;ht_dictionary;ht_indexed_view;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_entries] o
       check (fun th -> can (term_match [] `ht_entries (ht_reference types nodes) vs tms`) (concl th))) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[UNWIND_THM1;UNWIND_THM2;RIGHT_EXISTS_AND_THM] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_goal_graph] THEN
    ASSUM_LIST (MAP_EVERY ASSUME_TAC o mapfilter (MATCH_MP HT_STORAGE_READS)) THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`ks:int64 list`;`ts:int64 list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    EXISTS_TAC `tms:int64 list` THEN ASM_REWRITE_TAC[]]);;

let ht_on_wire = new_definition
 `ht_on_wire (ctx:int64,nb:int64,nc:num,nh:int64,tybase:int64,tc:num,th:int64,tb:int64,
      tymax:num,base:int64,cap:num,heads:int64,mb:int64,slots:num) wire limit <=>
    wire = base /\ limit = cap`;;

let ht_pc_writes = new_definition
 `ht_pc_writes (stack:int64) pool =
    CONS (word_sub stack (word 3145784),3145784) (ht_projection_regions pool)`;;

let ht_pc_place = new_definition
 `ht_pc_place pc stack layout pool <=>
    ht_space layout /\ ht_known_clear layout (ht_pc_writes stack pool) /\
    ?cap base tbl masks cache wire limit.
      pool = (word_add (FST layout) (word 216),cap,base,tbl,masks,cache,wire,limit) /\
      ht_on_wire layout wire limit /\
      ht_precache_place pc stack (FST layout) cap base tbl masks cache wire limit`;;

let HT_PC_PROTECTED = prove
 (`!stack ctx cap base tbl masks cache wire limit s t.
    (ht_close_changes stack (word_add ctx (word 216)) cap base tbl masks 3145784 ,,
      MAYCHANGE [memory :> bytes64 (word_add (word_add ctx (word 216)) (word 48))] ,,
      MAYCHANGE [memory :> bytes(cache,4*(limit+1))]) s t
    ==> ht_protected (ht_pc_writes stack
         (word_add ctx (word 216),cap,base,tbl,masks,cache,wire,limit)) s t`,
  REWRITE_TAC[ht_close_changes;ht_pc_writes;ht_projection_regions] THEN
  REPEAT GEN_TAC THEN HT_PROTECT_TAC);;

let ht_pc_input_spec =
 `!layout lc lb tbl masks cache wire limit us vs s.
    ht_on_wire layout wire limit /\
    ht_linked (word_add (FST layout) (word 216),lc,lb,tbl,masks,cache,wire,limit) layout us vs s ==>
    ?names types named ts nodes ks used.
      ht_maps layout us vs types named s /\ ht_dag names types named ts /\
      LENGTH ts <= limit /\ used <= LENGTH ts /\
      read (memory :> bytes64 (word_add (FST layout) (word 72))) s = word(LENGTH ts) /\
      ht_project_live (word_add (FST layout) (word 216)) lc lb tbl masks cache wire
        named types ts nodes ks used s`;;

let HT_PC_INPUT = prove
 (ht_pc_input_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_on_wire;ht_linked;ht_known;FST] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_terms_store;ht_term_fields;ht_dictionary] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_terms_store`)) THEN
  UNDISCH_THEN `wire:int64 = base` SUBST_ALL_TAC THEN
  UNDISCH_THEN `limit:num = cap` SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`word_add ctx (word 216):int64`;`lc:num`;`lb:int64`;`tbl:int64`;`masks:int64`;
    `cache:int64`;`base:int64`;`cap:num`;`prior:num->type->bool`;`old:num->term->bool`;
    `s:x86state`;`names:num->string->bool`;`types:num->type->bool`;
    `nodes:num->term->bool`;`ts:int64 list`] HT_PROJECTION_OPEN) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_STORAGE_READS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ps:num->ht_local->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;
    `nodes:num->term->bool`;`ts:int64 list`;`ps:num->ht_local->bool`;`ks:int64 list`;`used:num`] THEN
  ASM_REWRITE_TAC[ht_maps] THEN EXISTS_TAC `names:num->string->bool` THEN ASM_REWRITE_TAC[]);;

let ht_pc_filled = new_definition
 `ht_pc_filled ctx s <=>
    read (memory :> bytes64 (word_add (word_add ctx (word 216)) (word 48))) s =
    read (memory :> bytes64 (word_add ctx (word 72))) s`;;

let HT_PC_COUNT = prove
 (`!layout writes s t. ht_known_clear layout writes /\ ht_protected writes s t ==>
    read (memory :> bytes64 (word_add (FST layout) (word 72))) t =
    read (memory :> bytes64 (word_add (FST layout) (word 72))) s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known_clear;ht_term_regions;FST;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     let th' = MATCH_MP HT_PROTECTED_WORDS (CONJ th h) in
     let _ = find_term (fun x -> x = `64`) (concl th') in
     MP_TAC(SPEC `8` (REWRITE_RULE[ht_same_words] th')))) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_pc_run_spec =
 `!pc stack layout pool us vs ra.
    ht_pc_place pc stack layout pool ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_precache_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = FST layout /\ ht_linked pool layout us vs s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+790) /\ read RSP s = stack /\
          read RDI s = FST layout /\ read RSI s = word 1 /\
          ht_linked pool layout us vs s /\ ht_indexed_view (FST layout) vs s /\ ht_pc_filled (FST layout) s)
     (\s t. ht_claim_regs s t /\ ht_protected (ht_pc_writes stack pool) s t)`;;

let HT_PC_RUN = prove
 (ht_pc_run_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_pc_place;ensures] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
     is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "pool")) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let lay = mk_var("layout",type_of ht_layout_tm) in
  MP_TAC(SPECL [lay;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;`cache:int64`;
    `wire:int64`;`limit:num`;`us:type list`;`vs:term list`;`s:x86state`] HT_PC_INPUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;ht_t_ctx;`ra:int64`;`read RBX s`;`read R12 s`;
    `read R13 s`;`read R14 s`;`read R15 s`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `names:num->string->bool`;`named:num->term->bool`;`types:num->type->bool`;
    `nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`;`wire:int64`;`ts:int64 list`;
    `cache:int64`;`limit:num`] HT_PRECACHE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_close_regs];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_close_regs]) (LABEL_TAC "status"))
    (ASSUME_TAC o SPEC `wire:int64` o MATCH_MP HT_PC_PROTECTED)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  ASM_REWRITE_TAC[ht_claim_regs] THEN
  REMOVE_THEN "status" (DISJ_CASES_THEN STRIP_ASSUME_TAC o REWRITE_RULE[ht_precache_out]) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  FIRST_ASSUM (fun m ->
    let _ = check (fun th -> fst(strip_comb(concl th)) = `ht_maps`) m in
    FIRST_ASSUM (fun p -> FIRST_ASSUM (fun c ->
     ASSUME_TAC(MATCH_MP HT_MAPS_KEEP (CONJ m (CONJ p c)))))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_linked] THEN MAP_EVERY EXISTS_TAC
      [`types:num->type->bool`;`named:num->term->bool`] THEN
    CONJ_TAC THENL [MATCH_MP_TAC HT_MAPS_KNOWN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC HT_PROJECTION_SAVE THEN
    MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`ts:int64 list`;`nodes':num->ht_local->bool`;
      `ks':int64 list`;`LENGTH(ts:int64 list)`] THEN ASM_REWRITE_TAC[LE_REFL];
    CONJ_TAC THENL [ALL_TAC;
      FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h -> ASSUME_TAC(MATCH_MP HT_PC_COUNT (CONJ th h)))) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_live] o
        check (fun th -> fst(strip_comb(concl th)) = `ht_project_live` && rand(concl th) = `t:x86state`)) THEN
      ASM_REWRITE_TAC[ht_pc_filled]] THEN
    MATCH_MP_TAC HT_MAPS_VIEW THEN
    MAP_EVERY EXISTS_TAC [`us:type list`;`types:num->type->bool`;`named:num->term->bool`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_COMPLETE THEN
    MAP_EVERY EXISTS_TAC [`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;`cache:int64`;
      `wire:int64`;`types:num->type->bool`;`ts:int64 list`;`nodes':num->ht_local->bool`;
      `ks':int64 list`;`names:num->string->bool`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_precache_place;LET_DEF;LET_END_DEF;
      ht_project_place;ht_project_layout;ht_project_site;ht_mclose_place] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_precache_place`)) THEN ASM_REWRITE_TAC[]]);;
