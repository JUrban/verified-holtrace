(* Derive the symbol and scheme lookups from the actual dictionary
   fields. All IDs, including type scheme variables, come from these
   stores. The symbol capacity is indexed by the name dictionary. *)
needs "../../proof/outer_plain.ml";;
needs "../outer-proof/opaque_address.ml";;

let ht_outer_names = new_definition
 `ht_outer_names layout = FST(SND(SND layout))`;;

let HT_OUTER_NAMES = prove
 (`!layout tys tms names types nodes s.
    ht_space layout /\ ht_sg_stores layout tys tms names types nodes s ==>
    ht_outer_names layout < 2 EXP 31 /\ ht_codes names /\
    (!i name. names i name ==> i <= ht_outer_names layout)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_sg_stores;ht_names_store;ht_dictionary;
      ht_outer_names;FST;SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ht_graph];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(ns:int64 list)` THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM (fun h -> FIRST_ASSUM (fun d ->
    MATCH_ACCEPT_TAC(CONJUNCT2(MATCH_MP HT_GRAPH_BOUND (CONJ h d))))));;

let HT_OUTER_TYPES = prove
 (`!nb tb mb names types nodes s.
    ht_goal_graph nb tb mb names types nodes s ==>
    ht_codes types /\ (!i a. types i a ==> i < 2 EXP 31) /\
    (!i a. types (val i) a ==> ht_tykey names types (read (memory :> bytes64 (ht_key_addr tb i)) s) a)`,
  REWRITE_TAC[ht_goal_graph] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ht_graph];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `LENGTH(ks:int64 list)` THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM (fun h -> FIRST_ASSUM (fun d ->
      MATCH_ACCEPT_TAC(CONJUNCT2(MATCH_MP HT_GRAPH_BOUND (CONJ h d)))));
    REPEAT STRIP_TAC THEN MATCH_MP_TAC (ISPEC `ht_tykey names` HT_GRAPH_FETCH) THEN
    MAP_EVERY EXISTS_TAC [`ks:int64 list`;`i:int64`;`tb:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[]]);;

let ht_outer_graph_spec =
 `!layout tys tms names types nodes tb s.
    ht_space layout /\ ht_sg_stores layout tys tms names types nodes s /\
    read (memory :> bytes64 (word_add (FST layout) (word 32))) s = tb ==>
    ht_od_graph (FST layout) names types nodes s /\
    (!i t. ht_slot tms i t ==> nodes (val(word_ushr (ht_og_slot (FST layout) i s) 32)) t) /\
    ht_codes types /\ (!i a. types i a ==> i < 2 EXP 31) /\
    (!i a. types (val i) a ==> ht_tykey names types (read (memory :> bytes64 (ht_key_addr tb i)) s) a)`;;

let HT_OUTER_GRAPH = prove
 (ht_outer_graph_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_SG_TABLES (CONJ (CONJUNCT1 h) (CONJUNCT1(CONJUNCT2 h)))) THEN
    MP_TAC(CONJUNCT2(CONJUNCT2 h))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_OD_GRAPH THEN MAP_EVERY EXISTS_TAC [`nb:int64`;`tb':int64`;`mb:int64`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_GOAL_ROOT THEN
    MAP_EVERY EXISTS_TAC [`nb:int64`;`tb':int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ht_og_slot;ht_cell] THEN MATCH_MP_TAC HT_SLOT_READ THEN
    MAP_EVERY EXISTS_TAC [`tms:term list`;`raw:int64 list`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP HT_OUTER_TYPES)]);;

let ht_shared_refs_spec =
 `!layout tys tms names types nodes s t area len.
    ht_space layout /\ ht_sg_stores layout tys tms names types nodes s /\
    ALL (nonoverlapping (area,len)) (ht_regions layout) /\
    nonoverlapping (area,len) (FST layout,408) /\
    ht_protected [(area,len)] s t ==>
    let ctx = FST layout in
    let fetch = \x. read (memory :> bytes64 x) s in
    let nb = fetch ctx in
    let tb = fetch (word_add ctx (word 32)) in
    let mb = fetch (word_add ctx (word 64)) in
    read (memory :> bytes64 ctx) t = nb /\
    read (memory :> bytes64 (word_add ctx (word 32))) t = tb /\
    read (memory :> bytes64 (word_add ctx (word 64))) t = mb /\
    ht_goal_graph nb tb mb names types nodes t /\
    (!i x. ht_slot tms i x ==> nodes (val(word_ushr (ht_og_slot ctx i t) 32)) x) /\
    ht_od_graph ctx names types nodes t`;;

let HT_SHARED_CTX_WORDS = prove
 (`!ctx area:int64. !len. nonoverlapping (area,len) (ctx,408) ==>
    nonoverlapping (ctx,8) (area,len) /\
    nonoverlapping (word_add ctx (word 32),8) (area,len) /\
    nonoverlapping (word_add ctx (word 64),8) (area,len) /\
    nonoverlapping (word_add ctx (word 368),8) (area,len) /\
    nonoverlapping (word_add ctx (word 376),8) (area,len) /\
    nonoverlapping (word_add ctx (word 384),8) (area,len)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_SHARED_REFS = prove
 (ht_shared_refs_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  let args = [mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] in
  MP_TAC(SPECL (args @ [`area:int64`;`len:num`;`s:x86state`;`t:x86state`]) HT_SG_STABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL (args @ [`t:x86state`]) HT_SG_TABLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (args @ [`tb:int64`;`t:x86state`]) HT_OUTER_GRAPH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SHARED_CTX_WORDS) THEN
  MAP_EVERY (fun q ->
    MP_TAC(SPECL [q;`[(area:int64,len:num)]`;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];DISCH_THEN (SUBST1_TAC o SYM)])
    [ht_t_ctx;mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),`word 32:int64`);
     mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),`word 64:int64`)] THEN
  ASM_REWRITE_TAC[]);;
