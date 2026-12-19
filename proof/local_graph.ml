(* The projected dictionary has its own ID space. A bound occurrence
   uses (0,0,index), a free variable (0,named_id,0). An abstraction
   carries only the type ID of its binder and the closed body ID. *)
needs "../../proof/dag.ml";;
needs "../../proof/direct.ml";;

let ht_lref_shape = new_recursive_definition ht_local_ref_RECURSION
 `(ht_lref_shape (named:num->term->bool) (HBound k) a b <=> a = 0 /\ b = k) /\
  (ht_lref_shape named (HFree t) a b <=> ~(a = 0) /\ named a t /\ b = 0)`;;

let ht_lshape = new_recursive_definition ht_local_RECURSION
 `(ht_lshape named types nodes (HLeaf v) tag a b <=>
      tag = 0 /\ ht_lref_shape named v a b) /\
  (ht_lshape named types nodes (HEq ty) tag a b <=>
      tag = 1 /\ a = 0 /\ types b ty) /\
  (ht_lshape named types nodes (HSel ty) tag a b <=>
      tag = 1 /\ a = 1 /\ types b ty) /\
  (ht_lshape named types nodes (HApp f x) tag a b <=>
      tag = 2 /\ nodes a f /\ nodes b x) /\
  (ht_lshape named types nodes (HLam ty body) tag a b <=>
      tag = 3 /\ types a ty /\ nodes b body)`;;

let HT_LREF_SHAPE = prove
 (`(!named r s a b. ht_codes named /\
      ht_lref_shape named r a b /\ ht_lref_shape named s a b ==> r = s) /\
   (!named r a b c d. ht_codes named /\
      ht_lref_shape named r a b /\ ht_lref_shape named r c d ==> a = c /\ b = d)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `r:ht_local_ref` (cases "ht_local_ref")) THENL
   [STRUCT_CASES_TAC (ISPEC `s:ht_local_ref` (cases "ht_local_ref"));
    STRUCT_CASES_TAC (ISPEC `s:ht_local_ref` (cases "ht_local_ref"));
    ALL_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_lref_shape;ht_codes;ht_local_ref_INJ;ht_local_ref_DISTINCT] THEN MESON_TAC[]);;

let ht_lshape_decode_spec =
 `!named types nodes t u tag a b.
    ht_codes named /\ ht_codes types /\ ht_codes nodes /\
    ht_lshape named types nodes t tag a b /\ ht_lshape named types nodes u tag a b ==>
    t = u`;;

let HT_LSHAPE_DECODE = prove
 (ht_lshape_decode_spec,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:ht_local` (cases "ht_local")) THEN
  STRUCT_CASES_TAC (ISPEC `u:ht_local` (cases "ht_local")) THEN
  REWRITE_TAC[ht_lshape;ht_local_INJ;ht_local_DISTINCT] THEN
  REPEAT STRIP_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC (CONJUNCT1 HT_LREF_SHAPE) THEN ASM_MESON_TAC[] THEN NO_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_codes]) THEN ASM_MESON_TAC[]);;

let HT_LSHAPE_ENCODE = prove
 (`!named types nodes t tag a b tag' a' b'.
    ht_codes named /\ ht_codes types /\ ht_codes nodes /\
    ht_lshape named types nodes t tag a b /\ ht_lshape named types nodes t tag' a' b' ==>
    tag = tag' /\ a = a' /\ b = b'`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:ht_local` (cases "ht_local")) THEN
  REWRITE_TAC[ht_lshape] THENL
   [MESON_TAC[CONJUNCT2 HT_LREF_SHAPE];ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_codes] THEN MESON_TAC[]);;

let ht_lkey = new_definition
 `ht_lkey named types nodes k t <=>
     ?tag a b. tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
        ht_lshape named types nodes t tag a b /\ k = ht_pack tag a b`;;

let HT_LKEY_DECODE = prove
 (`!named types nodes k t u.
    ht_codes named /\ ht_codes types /\ ht_codes nodes /\
    ht_lkey named types nodes k t /\ ht_lkey named types nodes k u ==> t = u`,
  REWRITE_TAC[ht_lkey] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tag:num = tag' /\ a:num = a' /\ b:num = b'` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_PACK_INJ THEN ASM_MESON_TAC[];ASM_MESON_TAC[HT_LSHAPE_DECODE]]);;

let HT_LKEY_ENCODE = prove
 (`!named types nodes k l t.
    ht_codes named /\ ht_codes types /\ ht_codes nodes /\
    ht_lkey named types nodes k t /\ ht_lkey named types nodes l t ==> k = l`,
  REWRITE_TAC[ht_lkey] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tag:num = tag' /\ a:num = a' /\ b:num = b'` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_LSHAPE_ENCODE];ASM_REWRITE_TAC[]]);;

let HT_LKEY_EXTEND = prove
 (`!named types nodes k t named' types' nodes'.
    ht_lkey named types nodes k t /\
    (!i x. named i x ==> named' i x) /\ (!i x. types i x ==> types' i x) /\
    (!i x. nodes i x ==> nodes' i x)
    ==> ht_lkey named' types' nodes' k t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_lkey] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`tag:num`;`a:num`;`b:num`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ht_lshape named types nodes t tag a b` THEN
  STRUCT_CASES_TAC (ISPEC `t:ht_local` (cases "ht_local")) THEN
  REWRITE_TAC[ht_lshape] THENL
   [STRUCT_CASES_TAC (ISPEC `a':ht_local_ref` (cases "ht_local_ref")) THEN
    REWRITE_TAC[ht_lref_shape] THEN ASM_MESON_TAC[];ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  ASM_MESON_TAC[]);;

let HT_LCODEC = prove
 (`!named types. ht_codes named /\ ht_codes types ==> ht_codec (ht_lkey named types)`,
  REWRITE_TAC[ht_codec] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[HT_LKEY_DECODE]; ASM_MESON_TAC[HT_LKEY_ENCODE];
    MATCH_MP_TAC HT_LKEY_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`named:num->term->bool`;`types:num->type->bool`;
                          `nodes:num->ht_local->bool`] THEN ASM_REWRITE_TAC[]]);;

let HT_LGRAPH_EXTEND = prove
 (`!named types nodes ks named' types'.
    ht_graph (ht_lkey named types) nodes ks /\
    (!i x. named i x ==> named' i x) /\ (!i x. types i x ==> types' i x)
    ==> ht_graph (ht_lkey named' types') nodes ks`,
  REWRITE_TAC[ht_graph] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`k:int64`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `t:ht_local` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`id:num`;`t:ht_local`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`i:num`;`k:int64`] THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_LKEY_EXTEND THEN
  MAP_EVERY EXISTS_TAC [`named:num->term->bool`;`types:num->type->bool`;
                        `nodes:num->ht_local->bool`] THEN ASM_REWRITE_TAC[]);;

let HT_LGRAPH_ALPHA = prove
 (`!named types nodes ks i j t u.
    ht_graph (ht_lkey named types) nodes ks /\
    nodes i (ht_localize t []) /\ nodes j (ht_localize u []) ==>
    (i = j <=> ACONV t u)`,
  REWRITE_TAC[GSYM HT_LOCAL_ACONV] THEN MESON_TAC[HT_GRAPH_EQUALITY]);;

let HT_LGRAPH_INTERN = prove
 (`!named types nodes ks hash cap k t ks' id.
    ht_codes named /\ ht_codes types /\ ht_graph (ht_lkey named types) nodes ks /\
    ht_lkey named types nodes k t /\ ht_intern hash cap ks k = SOME(ks',id) ==>
    ?nodes'. ht_graph (ht_lkey named types) nodes' ks' /\ nodes' id t /\
             (!i x. nodes i x ==> nodes' i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_GRAPH_INTERN THEN
  MAP_EVERY EXISTS_TAC [`ks:int64 list`;`hash:int64->num`;`cap:num`;`k:int64`] THEN
  ASM_SIMP_TAC[HT_LCODEC]);;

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
