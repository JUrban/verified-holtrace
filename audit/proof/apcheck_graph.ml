(* Freeze one graph throughout a read-only traversal. Other regions,
   in particular its scratch stack, can change between visits. *)
needs "../../proof/acover.ml";;
needs "../../proof/avector.ml";;

let ht_pc_tables = new_definition
 `ht_pc_tables names types nodes tys tms
    (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) s <=>
    ht_names_store names ctx nb nc nh s /\
    ht_types_store names types tys ctx tybase tc th tb tymax s /\
    ht_terms_store names types nodes tms ctx base cap heads mb slots s`;;

let HT_PC_TABLES_KEEP = prove
 (`!layout names types nodes tys tms writes s t.
    ht_pc_tables names types nodes tys tms layout s /\
    ht_protected writes s t /\ ht_known_clear layout writes ==>
    ht_pc_tables names types nodes tys tms layout t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_pc_tables;ht_known_clear] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_NAMES;MATCH_MP_TAC HT_KEEP_TYPES;MATCH_MP_TAC HT_KEEP_TERMS] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let HT_PC_GRAPH = prove
 (`!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots names types nodes tys tms s.
    ht_pc_tables names types nodes tys tms
      (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) s /\
    tc < 2 EXP 31 /\ cap < 2 EXP 31 ==>
    ht_goal_graph nb tybase base names types nodes s`,
  REWRITE_TAC[ht_pc_tables;ht_names_store;ht_types_store;ht_terms_store;ht_dictionary;ht_goal_graph] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUM_LIST (MAP_EVERY ASSUME_TAC o mapfilter (MATCH_MP HT_STORAGE_READS)) THEN
  MAP_EVERY EXISTS_TAC [`ns:int64 list`;`ks:int64 list`;`ts:int64 list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_PC_ACCESS = prove
 (`!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots names types nodes tys tms s j p.
    ht_pc_tables names types nodes tys tms
       (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) s /\
    tc < 2 EXP 31 /\ cap < 2 EXP 31 /\ ht_slot tms j p ==>
    read (memory :> bytes64 ctx) s = nb /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tybase /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 120))) s = mb /\
    nodes (val(word_ushr (read (memory :> bytes64 (word_add mb (word(8*j)))) s) 32)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_goal_graph nb tybase base names types nodes s` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_PC_GRAPH THEN MAP_EVERY EXISTS_TAC
     [`ctx:int64`;`nc:num`;`nh:int64`;`tc:num`;`th:int64`;`tb:int64`;`tymax:num`;
      `cap:num`;`heads:int64`;`mb:int64`;`slots:num`;`tys:type list`;`tms:term list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY (fun def ->
    FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL def))) THEN STRIP_TAC)
    [ht_pc_tables;ht_names_store;ht_name_fields;ht_types_store;ht_type_fields;ht_terms_store;ht_term_fields] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_GOAL_ROOT THEN
  MAP_EVERY EXISTS_TAC [`nb:int64`;`tybase:int64`;`base:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`s:x86state`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SLOT_READ THEN MAP_EVERY EXISTS_TAC [`tms:term list`;`tms':int64 list`] THEN
  ASM_REWRITE_TAC[]);;

let HT_PC_SITE = prove
 (`!pc area names types nodes tys tms ctx nb nc nh tybase tc th tb tymax base cap heads mb slots s t.
    ht_pc_tables names types nodes tys tms
      (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) s /\
    tc < 2 EXP 31 /\ cap < 2 EXP 31 /\
    ht_known_clear (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots)
       [(ht_visit_area area,3145768)] /\
    nonoverlapping (word pc,659) (ht_visit_area area,3145768) /\
    bytes_loaded s (word pc) ht_acover_mc /\ read memory t = read memory s ==>
    ht_ac_site pc area nb tybase base names types nodes t`,
  REWRITE_TAC[ht_ac_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ht_protected [(ht_visit_area area,3145768)] s u` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;READ_COMPONENT_COMPOSE;ASSUME `read memory t = read memory s`]) THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;GSYM ht_input]) THEN
    REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`[(ht_visit_area area,3145768)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[fst HT_ACOVER_EXEC;ALL];ALL_TAC] THEN
  MP_TAC(ISPECL (striplist dest_pair ht_layout_tm @
    [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `tys:type list`;`tms:term list`;`u:x86state`]) HT_PC_GRAPH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[]] THEN MATCH_MP_TAC HT_PC_TABLES_KEEP THEN
  MAP_EVERY EXISTS_TAC [`[(ht_visit_area area,3145768)]`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_pc_prepare_spec =
 `!pc area layout prior old tys tms j p (i:int64) vs s.
    ht_space layout /\ ht_known (ht_add_graph prior (val i) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s /\
    ht_slot tms j p /\ ht_known_clear layout [(ht_visit_area area,3145768)] /\
    nonoverlapping (word pc,659) (ht_visit_area area,3145768) /\ bytes_loaded s (word pc) ht_acover_mc ==>
    ?nb tb mb names types nodes slots packed.
      read (memory :> bytes64 (FST layout)) s = nb /\
      read (memory :> bytes64 (word_add (FST layout) (word 32))) s = tb /\
      read (memory :> bytes64 (word_add (FST layout) (word 64))) s = mb /\
      read (memory :> bytes64 (word_add (FST layout) (word 120))) s = slots /\
      read (memory :> bytes64 (word_add slots (word(8*j)))) s = packed /\
      types (val i) (ht_tyargs (MAP Tyvar vs)) /\ nodes (val(word_ushr packed 32)) p /\
      !t. read memory t = read memory s ==> ht_ac_site pc area nb tb mb names types nodes t`;;

let HT_PC_PREPARE = prove
 (ht_pc_prepare_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_known;FST] THEN
  MAP_EVERY X_GEN_TAC ([`pc:num`;`area:int64`] @ striplist dest_pair ht_layout_tm) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (list_mk_comb(`ht_pc_tables`,[`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`;`tys:type list`;`tms:term list`;ht_layout_tm;`s:x86state`]))
    ASSUME_TAC THENL [ASM_REWRITE_TAC[ht_pc_tables];ALL_TAC] THEN
  MP_TAC(SPEC_ALL HT_PC_ACCESS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`nb:int64`;`tybase:int64`;`base:int64`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;`mb:int64`;
    `read (memory :> bytes64 (word_add mb (word(8*j)))) s`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ht_add_graph];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC_ALL HT_PC_SITE) THEN ASM_REWRITE_TAC[]);;
