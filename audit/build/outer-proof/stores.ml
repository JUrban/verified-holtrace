(* The shared declaration state couples two slot histories and three
   dictionaries. The logical maps can grow, preserving all old references. *)
needs "../outer-proof/wrapd.ml";;

let ht_names_store = new_definition
 `ht_names_store names ctx nb nc nh s <=>
     ?ns. ht_name_fields ctx nb nc nh (LENGTH ns) s /\
          ht_dictionary (ht_hash nc) nc nb nh (2 EXP 28) ns s /\
          ht_graph ht_namekey names ns`;;

let ht_types_store = new_definition
 `ht_types_store names types us ctx tybase tc th tb tymax s <=>
     ?ks tys. ht_type_fields ctx tybase tc th tb tymax (LENGTH ks) (LENGTH tys) s /\
          ht_dictionary (ht_hash tc) tc tybase th (2 EXP 28) ks s /\
          ht_graph (ht_tykey names) types ks /\
          LENGTH tys <= tymax /\ ht_arena tb tys s /\
          ht_entries (ht_type_slot types) us tys`;;

let ht_terms_store = new_definition
 `ht_terms_store names types nodes vs ctx base cap heads mb slots s <=>
     ?ts tms. ht_term_fields ctx base cap heads mb slots (LENGTH ts) (LENGTH tms) s /\
          ht_dictionary (ht_term_hash cap) cap base heads (2 EXP 28) ts s /\
          ht_dag names types nodes ts /\
          LENGTH tms <= slots /\ ht_arena mb tms s /\
          ht_entries (ht_reference types nodes) vs tms`;;

let ht_decls = new_definition
 `ht_decls (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us vs s <=>
     ?names types nodes.
       ht_names_store names ctx nb nc nh s /\
       ht_types_store names types us ctx tybase tc th tb tymax s /\
       ht_terms_store names types nodes vs ctx base cap heads mb slots s`;;

let HT_NAMES_STORE = prove
 (`!names ctx nb nc nh s.
     ht_names_store names ctx nb nc nh s ==> ht_codes names`,
  REWRITE_TAC[ht_names_store;ht_graph] THEN MESON_TAC[]);;

let HT_TYPES_STORE = prove
 (`!names types us ctx tybase tc th tb tymax s.
     ht_types_store names types us ctx tybase tc th tb tymax s ==> ht_codes types`,
  REWRITE_TAC[ht_types_store;ht_graph] THEN MESON_TAC[]);;

let HT_TERM_STORE = prove
 (`!names types nodes vs ctx base cap heads mb slots s.
     ht_terms_store names types nodes vs ctx base cap heads mb slots s ==> ht_codes nodes`,
  REWRITE_TAC[ht_terms_store;ht_dag] THEN MESON_TAC[]);;

let HT_NAMES_COMMIT = prove
 (`!names names' ctx nb nc nh s.
    ht_name_commit names names' ctx nb nc nh s <=>
    ht_names_store names' ctx nb nc nh s /\ (!i x. names i x ==> names' i x)`,
  REWRITE_TAC[ht_name_commit;ht_names_store] THEN MESON_TAC[]);;

let HT_TYPES_COMMIT = prove
 (`!names types us ty ctx tybase tc th tb tymax s.
    ht_type_commit names types us ty ctx tybase tc th tb tymax s ==>
    ?types'. ht_types_store names types' (CONS ty us) ctx tybase tc th tb tymax s /\
             (!i x. types i x ==> types' i x)`,
  REWRITE_TAC[ht_type_commit;ht_types_store] THEN MESON_TAC[]);;

let HT_TERMS_COMMIT = prove
 (`!names types nodes vs tm ctx base cap heads mb slots s.
    ht_term_commit names types nodes vs tm ctx base cap heads mb slots s ==>
    ?nodes'. ht_terms_store names types nodes' (CONS tm vs) ctx base cap heads mb slots s /\
             (!i x. nodes i x ==> nodes' i x)`,
  REWRITE_TAC[ht_term_commit;ht_terms_store] THEN MESON_TAC[]);;

let HT_TYPES_STORE_EXTEND = prove
 (`!names names' types us ctx tybase tc th tb tymax s.
    ht_types_store names types us ctx tybase tc th tb tymax s /\
    (!i x. names i x ==> names' i x)
    ==> ht_types_store names' types us ctx tybase tc th tb tymax s`,
  REWRITE_TAC[ht_types_store] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ks:int64 list`;`tys:int64 list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_TYPES_EXTEND]);;

let HT_TERMS_STORE_EXTEND = prove
 (`!names names' types types' nodes vs ctx base cap heads mb slots s.
    ht_terms_store names types nodes vs ctx base cap heads mb slots s /\
    ht_codes names' /\ ht_codes types' /\
    (!i x. names i x ==> names' i x) /\ (!i x. types i x ==> types' i x)
    ==> ht_terms_store names' types' nodes vs ctx base cap heads mb slots s`,
  REWRITE_TAC[ht_terms_store] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ts:int64 list`;`tms:int64 list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_DAG_EXTEND;
    MATCH_MP_TAC HT_REFERENCES_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`types:num->type->bool`;`nodes:num->term->bool`] THEN ASM_REWRITE_TAC[]] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`] THEN ASM_REWRITE_TAC[]);;

let HT_DECLS_TYPE = prove
 (`!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots us vs s names names' types nodes ty.
    ht_terms_store names types nodes vs ctx base cap heads mb slots s /\
    ht_names_store names' ctx nb nc nh s /\ (!i x. names i x ==> names' i x) /\
    ht_type_commit names' types us ty ctx tybase tc th tb tymax s
    ==> ht_decls (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) (CONS ty us) vs s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `types':num->type->bool` STRIP_ASSUME_TAC o MATCH_MP HT_TYPES_COMMIT) THEN
  REWRITE_TAC[ht_decls] THEN
  MAP_EVERY EXISTS_TAC [`names':num->string->bool`;`types':num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TERMS_STORE_EXTEND THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM (ACCEPT_TAC o MATCH_MP HT_NAMES_STORE);
    FIRST_ASSUM (ACCEPT_TAC o MATCH_MP HT_TYPES_STORE)]);;

let HT_DECLS_TERM = prove
 (`!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots us vs s names names' types nodes tm.
    ht_types_store names types us ctx tybase tc th tb tymax s /\
    ht_names_store names' ctx nb nc nh s /\ (!i x. names i x ==> names' i x) /\
    ht_term_commit names' types nodes vs tm ctx base cap heads mb slots s
    ==> ht_decls (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us (CONS tm vs) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `nodes':num->term->bool` STRIP_ASSUME_TAC o MATCH_MP HT_TERMS_COMMIT) THEN
  REWRITE_TAC[ht_decls] THEN
  MAP_EVERY EXISTS_TAC [`names':num->string->bool`;`types:num->type->bool`;`nodes':num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TYPES_STORE_EXTEND THEN
  EXISTS_TAC `names:num->string->bool` THEN ASM_REWRITE_TAC[]);;

let ht_clear_heads = new_definition
 `ht_clear_heads tbl s <=>
    !i. i < 2 EXP 28 ==> read (memory :> bytes64 (word_add tbl (word(8*i)))) s = word 0`;;

let HT_DECLS_EMPTY = prove
 (`!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots s.
    ht_name_fields ctx nb nc nh 0 s /\
    ht_type_fields ctx tybase tc th tb tymax 0 0 s /\
    ht_term_fields ctx base cap heads mb slots 0 0 s /\
    ht_clear_heads nh s /\ ht_clear_heads th s /\ ht_clear_heads heads s ==>
    ht_decls (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) [] [] s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_clear_heads;ht_decls;ht_names_store;ht_types_store;
              ht_terms_store] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`\i:num x:string. F`;`\i:num x:type. F`;`\i:num x:term. F`] THEN
  REPEAT CONJ_TAC THENL [EXISTS_TAC `[]:int64 list`;ALL_TAC;ALL_TAC] THEN
  TRY (MAP_EVERY EXISTS_TAC [`[]:int64 list`;`[]:int64 list`]) THEN
  ASM_REWRITE_TAC[HT_GRAPH_EMPTY;HT_DICTIONARY_EMPTY;LENGTH;LE_0;ht_arena;ht_entries;LT] THEN
  MATCH_MP_TAC HT_DAG_EMPTY THEN REWRITE_TAC[ht_codes]);;

let HT_ADVANCE_TYPE = prove
 (`!k xs us vs db ns pending ty. (k = 97 \/ k = 98) /\
     ht_read_tyline us (CONS k xs) = SOME ty ==>
     ht_advance (CONS k xs) (us,vs,db,ns,pending) = SOME(CONS ty us,vs,db,ns,pending)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_advance;ht_kind;HD;ARITH_EQ;ht_bind]);;

let HT_ADVANCE_TERM = prove
 (`!k xs us vs db ns pending tm. (k = 99 \/ k = 100 \/ k = 101 \/ k = 102) /\
     ht_read_tmline us vs (CONS k xs) = SOME tm ==>
     ht_advance (CONS k xs) (us,vs,db,ns,pending) = SOME(us,CONS tm vs,db,ns,pending)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_advance;ht_kind;HD;ARITH_EQ;ht_bind]);;
