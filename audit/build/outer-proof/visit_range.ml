(* The absolute cell numbers in the parent theorem select precisely
   the roots checked by the free-variable scan. *)
needs "../outer-proof/absopen.ml";;
needs "../outer-proof/cached_link.ml";;

let ht_visit_roots_spec =
 `!h cells slots start nb tb mb names types nodes s.
    ht_goal_graph nb tb mb names types nodes s /\
    start + LENGTH h < 2 EXP 61 /\
    (!j. j < LENGTH h ==> ht_reference types nodes (EL j h)
          (ht_claim_word cells slots (start+j) s))
    ==> ht_visit_list nodes slots (ht_cell cells start)
          (ht_cell cells (start+LENGTH h)) h s`;;

let HT_VISIT_ROOTS = prove
 (ht_visit_roots_spec,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_visit_list;LENGTH;ADD_CLAUSES];FIRST_X_ASSUM (LABEL_TAC "ih")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "graph")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "refs"))) THEN
  REWRITE_TAC[ht_visit_list;ht_cell;HT_FLAT_SLOT;HT_FLAT_NEXT] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN MATCH_MP_TAC HT_FLAT_NE THEN ASM_REWRITE_TAC[];
    USE_THEN "graph" (fun g -> USE_THEN "refs" (fun refs ->
      ACCEPT_TAC (MATCH_MP HT_GOAL_ROOT (CONJ g
       (REWRITE_RULE[LT_0;EL;HD;ADD_CLAUSES] (SPEC `0` refs))))));
    USE_THEN "ih" (MP_TAC o SPECL [`cells:int64`;`slots:int64`;`start+1`;
      `nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`s:x86state`]) THEN
    REWRITE_TAC[ht_cell;ARITH_RULE `(s+1)+n=s+SUC n`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    USE_THEN "refs" (MP_TAC o SPEC `SUC j`) THEN REWRITE_TAC[LT_SUC;EL;TL]]);;

let ht_visit_lookup_spec =
 `!cells ends used tms db s slots types nodes ws i h p nb tb mb names start.
    ht_archive cells ends used tms db s /\ used <= 2 EXP 61 /\
    LENGTH tms < 2 EXP 64 /\ ht_entries (ht_reference types nodes) tms ws /\
    ht_arena slots ws s /\ ht_slot db i (h,p) /\
    ht_goal_graph nb tb mb names types nodes s /\
    ht_boundary ends i s = word start /\ start < 2 EXP 61
    ==> ht_visit_list nodes slots (ht_cell cells start) (ht_cell cells (start+LENGTH h)) h s`;;

let HT_VISIT_LOOKUP = prove
 (ht_visit_lookup_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL HT_ARCHIVE_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `start:num = u` SUBST1_TAC THENL
   [SUBGOAL_THEN `word start:int64 = word u` MP_TAC THENL
     [ASM_MESON_TAC[];REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
      SUBGOAL_THEN `start < 2 EXP 64 /\ u < 2 EXP 64` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT]]];
    MATCH_MP_TAC (INST [`u:num`,`start:num`] (SPEC_ALL HT_VISIT_ROOTS)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let ht_visit_bases = new_definition
 `ht_visit_bases (ctx:int64,nb:int64,nc:num,nh:int64,tybase:int64,tc:num,th:int64,tb:int64,
      tymax:num,base:int64,cap:num,heads:int64,mb:int64,slots:num) = (base,mb)`;;

let ht_visit_maps_spec =
 `!layout us vs types nodes s. ht_space layout /\ ht_maps layout us vs types nodes s ==>
    LENGTH vs < 2 EXP 64 /\
    read (memory :> bytes64 (word_add (FST layout) (word 64))) s = FST(ht_visit_bases layout) /\
    read (memory :> bytes64 (word_add (FST layout) (word 120))) s = SND(ht_visit_bases layout) /\
    ?nb tb names ws.
      ht_goal_graph nb tb (FST(ht_visit_bases layout)) names types nodes s /\
      ht_entries (ht_reference types nodes) vs ws /\ ht_arena (SND(ht_visit_bases layout)) ws s`;;

let HT_VISIT_MAPS = prove
 (ht_visit_maps_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_maps;ht_names_store;ht_types_store;ht_terms_store;
      ht_name_fields;ht_type_fields;ht_term_fields;ht_dictionary;ht_visit_bases;FST;SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_entries] o
       check (fun th -> can (term_match [] `ht_entries (ht_reference types nodes) vs tms`) (concl th))) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  let base ws = FIRST_ASSUM (fun th ->
    let f,args = strip_comb(concl th) in
    if f = `ht_storage` && el 1 args = ws then EXISTS_TAC (el 2 args)
    else failwith "base") in
  base `ns:int64 list` THEN base `ks:int64 list` THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`tms:int64 list`] THEN
  ASM_REWRITE_TAC[ht_goal_graph] THEN
  ASSUM_LIST (MAP_EVERY ASSUME_TAC o mapfilter (MATCH_MP HT_STORAGE_READS)) THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`ks:int64 list`;`ts:int64 list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ht_visit_view = new_definition
 `ht_visit_view ctx tms work s <=>
    LENGTH tms < 2 EXP 64 /\
    ?base slots types nodes.
      read (memory :> bytes64 (word_add ctx (word 64))) s = base /\
      read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
      !t. ht_protected [(work,3145728)] s t ==>
       ?nb tb names ws. ht_goal_graph nb tb base names types nodes t /\
        ht_entries (ht_reference types nodes) tms ws /\ ht_arena slots ws t`;;

let HT_VISIT_VIEW = prove
 (`!layout us vs work s. ht_space layout /\ ht_decls layout us vs s /\
       ht_known_clear layout [(work,3145728)] ==> ht_visit_view (FST layout) vs work s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?types nodes. ht_maps layout us vs types nodes s` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ht_decls layout us vs s` THEN
    SPEC_TAC(mk_var("layout",type_of ht_layout_tm),mk_var("layout",type_of ht_layout_tm)) THEN
    REWRITE_TAC[FORALL_PAIR_THM;ht_decls;ht_maps] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPEC_ALL HT_VISIT_MAPS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[ht_visit_view] THEN
  MAP_EVERY EXISTS_TAC [`FST(ht_visit_bases layout)`;`SND(ht_visit_bases layout)`;
     `types:num->type->bool`;`nodes:num->term->bool`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  MP_TAC (INST [`t:x86state`,`s:x86state`] (SPEC_ALL HT_VISIT_MAPS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_MAPS_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`[(work:int64,3145728)]`] THEN ASM_REWRITE_TAC[];
    MESON_TAC[]]);;

let HT_VISIT_STORAGE = prove
 (`!cells ends used room limit tms db s t i writes.
    ht_archive cells ends used tms db s /\ used <= room /\ LENGTH db <= limit /\ i < LENGTH db /\
    ALL (nonoverlapping (cells,8*room)) writes /\
    ALL (nonoverlapping (ends,8*(limit+1))) writes /\ ht_protected writes s t
    ==> ht_archive cells ends used tms db t /\ ht_boundary ends i t = ht_boundary ends i s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let saved a len = MATCH_MP HT_PROTECTED_WORDS
     (CONJ (ASSUME `ht_protected writes s t`)
       (ASSUME (subst [a,`a:int64`;len,`len:num`]
            `ALL (nonoverlapping (a:int64,len)) writes`))) in
  let ends = saved `ends:int64` `8*(limit+1)` in
  ASSUME_TAC ends THEN ASSUME_TAC(saved `cells:int64` `8*room`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC (SPEC_ALL HT_ARCHIVE_ROOM) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_boundary] THEN MATCH_MP_TAC (SPEC `8*i` (REWRITE_RULE[ht_same_words] ends))
    THEN ASM_ARITH_TAC]);;

let ht_visit_ready = new_definition
 `ht_visit_ready pc work base slots nodes b v cells u h s <=>
    ht_visit_site pc base nodes work s /\ nodes (val (b:int64)) v /\
    !t. ht_protected [(work,3145728)] s t ==>
      ht_visit_list nodes slots (ht_cell cells u) (ht_cell cells (u+LENGTH h)) h t`;;

let ht_visit_prepare_spec =
 `!pc work ctx cells ends room limit tms db s i j v h p.
    ht_visit_view ctx tms work s /\
    ht_proof_store ctx cells ends room limit tms db s /\
    ht_slot tms i v /\ ht_slot db j (h,p) /\
    nonoverlapping (word pc,140) (work,3145728) /\
    nonoverlapping (cells,8*room) (work,3145728) /\
    nonoverlapping (ends,8*(limit+1)) (work,3145728) /\ bytes_loaded s (word pc) ht_visit_mc
    ==> ?base slots nodes b u k ns ts.
       read (memory :> bytes64 (word_add ctx (word 64))) s = base /\
       read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
       read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
       read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
       read (memory :> bytes64 (ht_cell slots i)) s = b /\
       ht_boundary ends j s = word u /\ ht_boundary ends (SUC j) s = word(u+LENGTH h+1) /\
       read (memory :> bytes64 (ht_key_addr base (word_ushr b 32))) s = k /\
       ht_key ns ts nodes k v /\ i < 2 EXP 64 /\ j < 2 EXP 64 /\ u + LENGTH h < 2 EXP 61 /\
       ht_visit_ready pc work base slots nodes (word_ushr b 32) v cells u h s`;;

let HT_VISIT_PREPARE = prove
 (ht_visit_prepare_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_visit_view;ht_proof_store] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th ->
    let spec = SPEC `s:x86state` th in
    if not(is_imp(concl spec)) then failwith "stable" else
    LABEL_TAC "stable" th THEN MP_TAC spec) THEN
  ANTS_TAC THENL [REWRITE_TAC[ht_protected];STRIP_TAC] THEN
  MP_TAC (SPEC_ALL HT_ARCHIVE_LOOKUP |> INST [`j:num`,`i:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;STRIP_TAC] THEN
  let packed = `read (memory :> bytes64 (ht_cell slots i)) s` in
  SUBGOAL_THEN (mk_icomb(`(nodes:num->term->bool)
     (val(word_ushr (read (memory :> bytes64 (ht_cell slots i)) s) 32))`,`v:term`)) ASSUME_TAC THENL
   [MATCH_MP_TAC HT_GOAL_ROOT THEN
    MAP_EVERY EXISTS_TAC [`nb:int64`;`tb:int64`;`base:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`s:x86state`] THEN ASM_REWRITE_TAC[ht_cell] THEN
    MATCH_MP_TAC HT_SLOT_READ THEN MAP_EVERY EXISTS_TAC [`tms:term list`;`ws:int64 list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`base:int64`;`slots:int64`;`nodes:num->term->bool`;packed;`start:num`;
      `read (memory :> bytes64 (ht_key_addr base (word_ushr (read (memory :> bytes64 (ht_cell slots i)) s) 32))) s`;
      `names:num->string->bool`;`types:num->type->bool`] THEN
  ASM_REWRITE_TAC[ht_visit_ready;ht_visit_site] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_VIEW_CODES) THEN
  SUBGOAL_THEN `i < LENGTH (tms:term list) /\ j < LENGTH (db:(term list#term)list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_slot];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL
   [MATCH_MP_TAC HT_VIEW_KEY THEN MAP_EVERY EXISTS_TAC [`nb:int64`;`tb:int64`;`base:int64`;`s:x86state`;
     `word_ushr (read (memory :> bytes64 (ht_cell slots i)) s) 32`] THEN ASM_REWRITE_TAC[];
    ALL_TAC;ALL_TAC]
   THEN X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  USE_THEN "stable" (fun th -> STRIP_ASSUME_TAC
      (MATCH_MP (SPEC `t:x86state` th) (ASSUME `ht_protected [(work,3145728)] s t`)))
   THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
      MAP_EVERY EXISTS_TAC [`[(work:int64,3145728)]`;`s:x86state`] THEN
      ASM_REWRITE_TAC[ALL;fst HT_VISIT_EXEC;ht_input;GSYM bytes_loaded];
      REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`names':num->string->bool`;`types:num->type->bool`] THEN
      MATCH_MP_TAC HT_VIEW_KEY THEN MAP_EVERY EXISTS_TAC [`nb':int64`;`tb':int64`;`base:int64`;
        `t:x86state`;`i':int64`] THEN ASM_REWRITE_TAC[]];
    MP_TAC (INST [`j:num`,`i:num`;`[(work:int64,3145728)]`,`writes:(int64#num)list`]
      (SPEC_ALL HT_VISIT_STORAGE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];STRIP_TAC] THEN
    MATCH_MP_TAC (INST [`j:num`,`i:num`;`t:x86state`,`s:x86state`;
      `nb':int64`,`nb:int64`;`tb':int64`,`tb:int64`;`base:int64`,`mb:int64`;
      `names':num->string->bool`,`names:num->string->bool`;`ws':int64 list`,`ws:int64 list`]
      (SPEC_ALL HT_VISIT_LOOKUP)) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
