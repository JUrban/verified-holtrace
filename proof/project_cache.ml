(* The cache is indexed by named IDs. Every filled slot denotes a
   projection in the empty environment, including terms with free variables. *)
needs "../../proof/project_nodes.ml";;

let ht_cache = new_definition
 `ht_cache named nodes cache used s <=>
    !i. 0 < i /\ i <= used ==> !t. named i t ==>
      ?j. nodes j (ht_localize t []) /\
          read (memory :> bytes32 (word_add cache (word(4*i)))) s = word j`;;

let HT_CACHE_EMPTY = prove
 (`!named nodes cache s. ht_cache named nodes cache 0 s`,
  REWRITE_TAC[ht_cache;ARITH_RULE `~(0 < i /\ i <= 0)`]);;

let HT_CACHE_EXTEND = prove
 (`!named nodes ns cache used s.
    (!j x. nodes j x ==> ns j x) /\ ht_cache named nodes cache used s
    ==> ht_cache named ns cache used s`,
  REWRITE_TAC[ht_cache] THEN MESON_TAC[]);;

let HT_CACHE_PUBLISH = prove
 (`!named nodes cache used s t j.
    ht_codes named /\ named (SUC used) t /\ nodes j (ht_localize t []) /\
    ht_cache named nodes cache used s /\
    read (memory :> bytes32 (word_add cache (word(4*SUC used)))) s = word j
    ==> ht_cache named nodes cache (SUC used) s`,
  REWRITE_TAC[ht_cache;ht_codes;ARITH_RULE `i <= SUC n <=> i <= n \/ i = SUC n`] THEN
  MESON_TAC[]);;

let HT_CACHE_ALPHA = prove
 (`!named types nodes ks cache used s i j x y.
    ht_graph (ht_lkey named types) nodes ks /\ LENGTH ks < 2 EXP 31 /\
    ht_cache named nodes cache used s /\
    0 < i /\ i <= used /\ named i x /\ 0 < j /\ j <= used /\ named j y
    ==> (read (memory :> bytes32 (word_add cache (word(4*i)))) s =
         read (memory :> bytes32 (word_add cache (word(4*j)))) s <=> ACONV x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_cache] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th ->
    MAP_EVERY (fun (i,x) -> MP_TAC(SPEC i th) THEN ASM_REWRITE_TAC[] THEN
       DISCH_THEN(MP_TAC o SPEC x) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC)
      [`i:num`,`x:term`;`j:num`,`y:term`]) THEN
  SUBGOAL_THEN `j' < 2 EXP 31 /\ j'' < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_SIMP_TAC[HT_PROJECT_U32] THEN ASM_MESON_TAC[HT_LGRAPH_ALPHA]]);;


let HT_RECORD_EXISTS = prove
 (`!ks i. i < LENGTH ks ==> ?k. MEM (i,k) (ht_records ks)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;ht_records;MEM;LT;PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

let HT_GRAPH_TOTAL = prove
 (`!key nodes ks i.
    ht_graph key nodes ks /\ 0 < i /\ i <= LENGTH ks
    ==> ?t:A. nodes i t`,
  REWRITE_TAC[ht_graph] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `i:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THENL
   [ASM_ARITH_TAC;ASM_MESON_TAC[HT_RECORD_EXISTS;LE_SUC_LT]]);;

let HT_CACHE_NAMED = prove
 (`!key named ns ks nodes cache used (s:x86state).
    ht_graph key named ks /\ ht_codes ns /\ (!i x. named i x ==> ns i x) /\
    used <= LENGTH ks /\ ht_cache named nodes cache used s
    ==> ht_cache ns nodes cache used s`,
  REWRITE_TAC[ht_cache] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `t:term` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x:term. named (i:num) x` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_GRAPH_TOTAL THEN MAP_EVERY EXISTS_TAC
      [`key:(num->term->bool)->int64->term->bool`;`ks:int64 list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[ht_codes]]);;


let HT_LGRAPH_HAS_KEY = prove
 (`!named types nodes ks i t. ht_graph (ht_lkey named types) nodes ks /\ nodes i t
    ==> ?tag a b. ht_lshape named types nodes t tag a b`,
  REWRITE_TAC[ht_graph;ht_lkey] THEN MESON_TAC[]);;

let ht_lgraph_cover_spec =
 `!t named types nodes ks i v.
    ht_graph (ht_lkey named types) nodes ks /\ nodes i t /\ ht_occurs t v
    ==> ?j. named j v`;;


let HT_LGRAPH_COVER = prove
 (ht_lgraph_cover_spec,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_occurs] THEN
  REPEAT CONJ_TAC THEN REPEAT (GEN_TAC ORELSE DISCH_TAC) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`i:num`] HT_LGRAPH_HAS_KEY) THEN
  DISCH_THEN (fun th -> FIRST_ASSUM (fun nd -> FIRST_ASSUM (fun gr ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_lshape] (MATCH_MP th (CONJ gr nd)))))) THEN
  ASM_MESON_TAC[ht_lref_shape]);;

let HT_LSTORE_EXTEND = prove
 (`!named types nodes ks p cap base tbl masks s ns ts.
    ht_codes named /\ ht_codes ns /\
    (!i x. named i x ==> ns i x) /\ (!i x. types i x ==> ts i x) /\
    ht_lstore named types nodes ks p cap base tbl masks s
    ==> ht_lstore ns ts nodes ks p cap base tbl masks s`,
  REWRITE_TAC[ht_lstore] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_LGRAPH_EXTEND THEN MAP_EVERY EXISTS_TAC
     [`named:num->term->bool`;`types:num->type->bool`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_lmasks] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ht_free_mask (ht_named_id named) x = ht_free_mask (ht_named_id ns) x`
     (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC HT_MASK_EXTEND THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[HT_LGRAPH_COVER];
      MATCH_MP_TAC HT_LMASK_READ THEN MAP_EVERY EXISTS_TAC
       [`types:num->type->bool`;`nodes:num->ht_local->bool`;`ks:int64 list`] THEN
      ASM_REWRITE_TAC[]]]);;
