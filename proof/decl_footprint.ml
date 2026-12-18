(* The context, three intern tables and the type/term slot arenas.
   Group all context fields in one region at the wrapper boundary. *)
needs "../../proof/footprint.ml";;
needs "../../proof/layout.ml";;
needs "../../proof/known.ml";;

let HT_SAME_SUBWORDS = prove
 (`!a n m k s t. ht_same_words (a,n) s t /\ k + m <= n ==>
    ht_same_words (word_add a (word k),m) s t`,
  REWRITE_TAC[ht_same_words;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let HT_DECL_HEADER = prove
 (`!ctx s t. ht_same_words (ctx,152) s t ==>
    ht_same_words (ctx,32) s t /\
    ht_same_words (word_add ctx (word 32),32) s t /\
    ht_same_words (word_add ctx (word 64),32) s t /\
    ht_same_words (word_add ctx (word 96),24) s t /\
    ht_same_words (word_add ctx (word 120),24) s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[WORD_RULE `(ctx:int64) = word_add ctx (word 0)`];ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  MATCH_MP_TAC HT_SAME_SUBWORDS THEN EXISTS_TAC `152` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_KNOWN_FOOTPRINT = prove
 (`!prior old layout us vs. ht_footprint (ht_regions layout) (ht_known prior old layout us vs)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_footprint;ht_regions;ht_known] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o MATCH_MP HT_AGREE_RANGES) STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DECL_HEADER) THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_names_store] o check (fun th ->
       fst(strip_comb(concl th)) = `ht_names_store`)) THEN
    REWRITE_TAC[ht_names_store] THEN STRIP_TAC THEN EXISTS_TAC `ns:int64 list` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_KEEP_NAME_FIELDS;MATCH_MP_TAC HT_KEEP_DICTIONARY];
    FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_types_store] o check (fun th ->
       fst(strip_comb(concl th)) = `ht_types_store`)) THEN
    REWRITE_TAC[ht_types_store] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ks:int64 list`;`tys:int64 list`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_KEEP_TYPE_FIELDS;MATCH_MP_TAC HT_KEEP_DICTIONARY;
      MATCH_MP_TAC HT_KEEP_ARENA THEN FIRST_ASSUM(fun th ->
       if is_comb(concl th) && fst(strip_comb(concl th)) = `(<=):num->num->bool`
       then EXISTS_TAC (rand(concl th)) else failwith "capacity")];
    FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_terms_store] o check (fun th ->
       fst(strip_comb(concl th)) = `ht_terms_store`)) THEN
    REWRITE_TAC[ht_terms_store] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ts:int64 list`;`tms:int64 list`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_KEEP_TERM_FIELDS;MATCH_MP_TAC HT_KEEP_DICTIONARY;
      MATCH_MP_TAC HT_KEEP_ARENA THEN FIRST_ASSUM(fun th ->
       if is_comb(concl th) && fst(strip_comb(concl th)) = `(<=):num->num->bool`
       then EXISTS_TAC (rand(concl th)) else failwith "capacity")]] THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_DECLS_FOOTPRINT = prove
 (`!layout us vs. ht_footprint (ht_regions layout) (ht_decls layout us vs)`,
  REWRITE_TAC[ht_footprint;GSYM HT_KNOWN_EMPTY] THEN
  MESON_TAC[ht_footprint;HT_KNOWN_FOOTPRINT]);;
