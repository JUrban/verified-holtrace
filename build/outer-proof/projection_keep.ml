(* The persistent part of the projection state. Only the named record
   pointer is stored here. The actual named records belong to ht_known. *)
needs "../outer-proof/alpha_return.ml";;
needs "../outer-proof/claim_handler.ml";;

let ht_projection_regions = new_definition
 `ht_projection_regions (p:int64,cap,base:int64,tbl:int64,masks:int64,cache:int64,wire:int64,limit) =
   [(p,72);(base,16*cap);(tbl,8*(2 EXP 28));(masks,4*(cap+1));(cache,4*(limit+1))]`;;

let ht_projection = new_definition
 `ht_projection (p,cap,base,tbl,masks,cache,wire,limit) prior old s <=>
    ht_codes old /\
    ?nodes ks used.
      used <= limit /\ (!i. 0 < i /\ i <= used ==> ?x. old i x) /\
      read (memory :> bytes64 (word_add p (word 40))) s = cache /\
      read (memory :> bytes64 (word_add p (word 48))) s = word used /\
      read (memory :> bytes64 (word_add p (word 56))) s = wire /\
      ht_cache old nodes cache used s /\ ht_plain_prefix old nodes used /\
      ht_mstore old prior nodes ks p cap base tbl masks s`;;

let HT_PROTECT_ID = prove
 (`!writes:(int64#num)list. !a n i.
     ALL (nonoverlapping (a,n)) writes /\ i+4 <= n ==>
     ALL (nonoverlapping (word_add a (word i),4)) writes`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` (cases "prod")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [NONOVERLAPPING_TAC; ASM_MESON_TAC[]]);;

let HT_PROTECTED_IDS = prove
 (`!writes s t a n. ht_protected writes s t /\ ALL (nonoverlapping (a,4*(n+1))) writes ==>
    !i. i <= n ==>
        read (memory :> bytes32 (word_add a (word(4*i)))) t =
        read (memory :> bytes32 (word_add a (word(4*i)))) s`,
  REWRITE_TAC[ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`word_add a (word(4*i)):int64`;`4`]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HT_PROTECT_ID THEN EXISTS_TAC `4*(n+1)` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[bytes32;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]]);;

let ht_projection_keep_spec =
 `!pool prior old s t writes.
    ht_projection pool prior old s /\ ht_protected writes s t /\
    ALLPAIRS nonoverlapping (ht_projection_regions pool) writes
    ==> ht_projection pool prior old t`;;

let ht_projection_tm = hd (snd(strip_comb(lhs(snd(strip_forall(concl ht_projection))))));;

let HT_PROJECTION_KEEP = prove
 (ht_projection_keep_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_projection;ht_projection_regions;ALLPAIRS;ht_mstore] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_projection_tm) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`] THEN
  MP_TAC(SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;`p:int64`;`72`]
      HT_PROTECTED_WORDS) THEN
  ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN (fun th ->
    MAP_EVERY (fun n -> ASSUME_TAC (CONV_RULE NUM_REDUCE_CONV
      (REWRITE_RULE[WORD_ADD_0] (SPEC (mk_small_numeral n) th)))) [0;8;16;24;32;40;48;56]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;`cache:int64`;`limit:num`]
      HT_PROTECTED_IDS) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ht_cache old nodes cache used s` THEN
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

let ht_projection_open_spec =
 `!p cap base tbl masks cache wire limit prior old s names types named ts.
    ht_projection (p,cap,base,tbl,masks,cache,wire,limit) prior old s /\
    ht_dag names types named ts /\ ht_key_reads ts wire s /\
    (!i x. prior i x ==> types i x) /\ (!i x. old i x ==> named i x)
    ==> ?nodes ks used. used <= LENGTH ts /\
        ht_project_live p cap base tbl masks cache wire named types ts nodes ks used s`;;

let ht_projection_save_spec =
 `!p cap base tbl masks cache wire limit s names types named ts nodes ks used.
    ht_project_live p cap base tbl masks cache wire named types ts nodes ks used s /\
    ht_dag names types named ts /\ used <= LENGTH ts /\ LENGTH ts <= limit
    ==> ht_projection (p,cap,base,tbl,masks,cache,wire,limit) types named s`;;

let HT_PROJECTION_OPEN = prove
 (ht_projection_open_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_projection;ht_project_live;HT_DAG_GRAPH] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_graph] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) = "ht_graph")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_CASES_TAC `used = 0` THENL [ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
    SUBGOAL_THEN `?x:term. named (used:num) x` STRIP_ASSUME_TAC THENL
     [UNDISCH_THEN `!i. 0 < i /\ i <= used ==> ?x:term. old i x` (MP_TAC o SPEC `used:num`) THEN
      ASM_REWRITE_TAC[LT_NZ;LE_REFL] THEN ASM_MESON_TAC[];ASM_MESON_TAC[HT_GRAPH_BOUND]];
    REWRITE_TAC[ht_cache] THEN REPEAT STRIP_TAC THEN
    UNDISCH_THEN `!i. 0 < i /\ i <= used ==> ?x:term. old i x` (MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ht_cache old nodes cache used s` THEN
    UNDISCH_TAC `ht_codes (named:num->term->bool)` THEN
    REWRITE_TAC[ht_cache;ht_codes] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC HT_PLAIN_EXTEND THEN EXISTS_TAC `old:num->term->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_MSTORE_EXTEND THEN MAP_EVERY EXISTS_TAC
      [`old:num->term->bool`;`prior:num->type->bool`] THEN ASM_REWRITE_TAC[]]);;

let HT_PROJECTION_SAVE = prove
 (ht_projection_save_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_projection;ht_project_live;HT_DAG_GRAPH] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[ht_graph];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (INST_TYPE [`:term`,`:A`] HT_GRAPH_TOTAL) THEN
  MAP_EVERY EXISTS_TAC [`ht_key names types`;`ts:int64 list`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
