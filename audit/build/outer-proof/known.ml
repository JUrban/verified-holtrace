(* The declaration interface can freeze the meanings of earlier IDs.
   Both maps are lower bounds. They need not describe the entire graph. *)
needs "../outer-proof/preserve.ml";;

let ht_known = new_definition
 `ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us vs s <=>
     ?names types nodes.
       ht_names_store names ctx nb nc nh s /\
       ht_types_store names types us ctx tybase tc th tb tymax s /\
       ht_terms_store names types nodes vs ctx base cap heads mb slots s /\
       (!i x. prior i x ==> types i x) /\ (!i x. old i x ==> nodes i x)`;;

let HT_KNOWN_EMPTY = prove
 (`!layout us vs s.
    ht_known (\i:num x:type. F) (\i:num x:term. F) layout us vs s <=> ht_decls layout us vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known;ht_decls]);;

let HT_KNOWN_DECLS = prove
 (`!prior old layout us vs s.
    ht_known prior old layout us vs s ==> ht_decls layout us vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known;ht_decls] THEN MESON_TAC[]);;

let HT_KNOWN_TYPE = prove
 (`!prior old ctx nb nc nh tybase tc th tb tymax base cap heads mb slots us vs s names names' types nodes ty.
    (!i x. prior i x ==> types i x) /\ (!i x. old i x ==> nodes i x) /\
    ht_terms_store names types nodes vs ctx base cap heads mb slots s /\
    ht_names_store names' ctx nb nc nh s /\ (!i x. names i x ==> names' i x) /\
    ht_type_commit names' types us ty ctx tybase tc th tb tymax s
    ==> ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) (CONS ty us) vs s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `types':num->type->bool` STRIP_ASSUME_TAC o MATCH_MP HT_TYPES_COMMIT) THEN
  REWRITE_TAC[ht_known] THEN
  MAP_EVERY EXISTS_TAC [`names':num->string->bool`;`types':num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC;ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC HT_TERMS_STORE_EXTEND THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM (ACCEPT_TAC o MATCH_MP HT_NAMES_STORE);
    FIRST_ASSUM (ACCEPT_TAC o MATCH_MP HT_TYPES_STORE)]);;

let HT_KNOWN_TERM = prove
 (`!prior old ctx nb nc nh tybase tc th tb tymax base cap heads mb slots us vs s names names' types nodes tm.
    (!i x. prior i x ==> types i x) /\ (!i x. old i x ==> nodes i x) /\
    ht_types_store names types us ctx tybase tc th tb tymax s /\
    ht_names_store names' ctx nb nc nh s /\ (!i x. names i x ==> names' i x) /\
    ht_term_commit names' types nodes vs tm ctx base cap heads mb slots s
    ==> ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us (CONS tm vs) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `nodes':num->term->bool` STRIP_ASSUME_TAC o MATCH_MP HT_TERMS_COMMIT) THEN
  REWRITE_TAC[ht_known] THEN
  MAP_EVERY EXISTS_TAC [`names':num->string->bool`;`types:num->type->bool`;`nodes':num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC;ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC HT_TYPES_STORE_EXTEND THEN
  EXISTS_TAC `names:num->string->bool` THEN ASM_REWRITE_TAC[]);;
