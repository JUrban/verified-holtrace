(* Transfer the unaffected stores between machine states using the
   disjointness of their region and the actual write footprint. *)
needs "../../proof/protect.ml";;

let HT_KEEP_ARENA = prove
 (`!base xs limit s t. ht_arena base xs s /\ LENGTH xs <= limit /\
    ht_same_words (base,8*limit) s t ==> ht_arena base xs t`,
  REWRITE_TAC[ht_arena;ht_same_words] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `8 * (LENGTH (xs:int64 list) - 1 - i)`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;ASM_SIMP_TAC[]]);;

let HT_KEEP_DICTIONARY = prove
 (`!cap base tbl ks s t.
    ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks s /\
    ht_same_words (base,16*cap) s t /\ ht_same_words (tbl,8*(2 EXP 24)) s t
    ==> ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks t`,
  REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads;ht_same_words] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun (_,w) ->
    let i = rand(rand(rand(rand(lhand(lhand w))))) in
    FIRST_ASSUM(fun th ->
      let eq = SPEC i th in
      if lhand(rand(concl eq)) = lhand w then MP_TAC eq else failwith "offset")) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC;ASM_MESON_TAC[]]));;

let HT_KEEP_FIELDS_TAC =
  REWRITE_TAC[ht_name_fields;ht_type_fields;ht_term_fields;ht_same_words] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  W(fun (_,w) ->
    FIRST_ASSUM(fun th ->
      tryfind (fun n ->
        let eq = CONV_RULE NUM_REDUCE_CONV
          (REWRITE_RULE[WORD_ADD_0;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]
             (SPEC (mk_small_numeral n) th)) in
        if lhand(concl eq) = lhand w then
          REWRITE_TAC[eq] THEN FIRST_ASSUM ACCEPT_TAC
        else failwith "offset")
        [0;8;16;24]));;

let HT_KEEP_NAME_FIELDS = prove
 (`!ctx nb nc nh nn s t.
    ht_name_fields ctx nb nc nh nn s /\ ht_same_words (ctx,32) s t ==>
    ht_name_fields ctx nb nc nh nn t`, HT_KEEP_FIELDS_TAC);;

let HT_KEEP_TYPE_FIELDS = prove
 (`!ctx tybase tc th tb tymax nk nw s t.
    ht_type_fields ctx tybase tc th tb tymax nk nw s /\
    ht_same_words (word_add ctx (word 32),32) s t /\
    ht_same_words (word_add ctx (word 96),24) s t ==>
    ht_type_fields ctx tybase tc th tb tymax nk nw t`, HT_KEEP_FIELDS_TAC);;

let HT_KEEP_TERM_FIELDS = prove
 (`!ctx base cap heads mb slots nk nw s t.
    ht_term_fields ctx base cap heads mb slots nk nw s /\
    ht_same_words (word_add ctx (word 64),32) s t /\
    ht_same_words (word_add ctx (word 120),24) s t ==>
    ht_term_fields ctx base cap heads mb slots nk nw t`, HT_KEEP_FIELDS_TAC);;

let ht_name_regions = new_definition
 `ht_name_regions (ctx:int64) nb nc nh =
    [(ctx,32);(nb,16*nc);(nh,8*(2 EXP 24))]`;;

let ht_type_regions = new_definition
 `ht_type_regions (ctx:int64) tybase tc th tb tymax =
    [(word_add ctx (word 32),32);(word_add ctx (word 96),24);
     (tybase,16*tc);(th,8*(2 EXP 24));(tb,8*tymax)]`;;

let ht_term_regions = new_definition
 `ht_term_regions (ctx:int64) base cap heads mb slots =
    [(word_add ctx (word 64),32);(word_add ctx (word 120),24);
     (base,16*cap);(heads,8*(2 EXP 24));(mb,8*slots)]`;;

let ht_keep_tac field limit =
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   ((MATCH_MP_TAC field ORELSE MATCH_MP_TAC HT_KEEP_DICTIONARY ORELSE
     (MATCH_MP_TAC HT_KEEP_ARENA THEN EXISTS_TAC limit)) THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC `writes:(int64#num)list` THEN
    ASM_REWRITE_TAC[]));;

let HT_KEEP_NAMES = prove
 (`!names ctx nb nc nh writes s t.
    ht_names_store names ctx nb nc nh s /\ ht_protected writes s t /\
    ALLPAIRS nonoverlapping (ht_name_regions ctx nb nc nh) writes
    ==> ht_names_store names ctx nb nc nh t`,
  REWRITE_TAC[ht_names_store;ht_name_regions;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `ns:int64 list` THEN ht_keep_tac HT_KEEP_NAME_FIELDS `0`);;

let HT_KEEP_TYPES = prove
 (`!names types us ctx tybase tc th tb tymax writes s t.
    ht_types_store names types us ctx tybase tc th tb tymax s /\ ht_protected writes s t /\
    ALLPAIRS nonoverlapping (ht_type_regions ctx tybase tc th tb tymax) writes
    ==> ht_types_store names types us ctx tybase tc th tb tymax t`,
  REWRITE_TAC[ht_types_store;ht_type_regions;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ks:int64 list`;`tys:int64 list`] THEN ht_keep_tac HT_KEEP_TYPE_FIELDS `tymax:num`);;

let HT_KEEP_TERMS = prove
 (`!names types nodes vs ctx base cap heads mb slots writes s t.
    ht_terms_store names types nodes vs ctx base cap heads mb slots s /\ ht_protected writes s t /\
    ALLPAIRS nonoverlapping (ht_term_regions ctx base cap heads mb slots) writes
    ==> ht_terms_store names types nodes vs ctx base cap heads mb slots t`,
  REWRITE_TAC[ht_terms_store;ht_term_regions;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ts:int64 list`;`tms:int64 list`] THEN ht_keep_tac HT_KEEP_TERM_FIELDS `slots:num`);;
