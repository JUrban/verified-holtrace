(* The dictionary represents a graph of syntax nodes. A key may refer
   to earlier IDs. Extending the ID map must preserve its interpretation. *)
needs "../../proof/fast.ml";;
needs "../../proof/terms.ml";;

let ht_codes = new_definition
 `ht_codes (R:num->A->bool) <=>
    (!i x y. R i x /\ R i y ==> x = y) /\
    (!i j x. R i x /\ R j x ==> i = j)`;;

let ht_codec = new_definition
 `ht_codec (key:(num->A->bool)->int64->A->bool) <=>
    (!nodes k t u. ht_codes nodes /\ key nodes k t /\ key nodes k u ==> t = u) /\
    (!nodes k l t. ht_codes nodes /\ key nodes k t /\ key nodes l t ==> k = l) /\
    (!nodes nodes' k t. key nodes k t /\ (!i x. nodes i x ==> nodes' i x)
                        ==> key nodes' k t)`;;

let ht_graph = new_definition
 `ht_graph (key:(num->A->bool)->int64->A->bool) nodes ks <=>
    ht_codes nodes /\ ht_canonical ks /\
    (!i k. MEM (i,k) (ht_records ks) ==>
           ?t. nodes (SUC i) t /\ key nodes k t) /\
    (!id t. nodes id t ==>
           ?i k. id = SUC i /\ MEM (i,k) (ht_records ks) /\ key nodes k t)`;;

let HT_GRAPH_EMPTY = prove
 (`!key:(num->A->bool)->int64->A->bool. ht_graph key (\i t. F) []`,
  REWRITE_TAC[ht_graph;ht_codes;HT_CANONICAL;ht_records;MEM]);;

let HT_GRAPH_EQUALITY = prove
 (`!key nodes ks i j x y.
    ht_graph key nodes ks /\ nodes i (x:A) /\ nodes j y ==> (i = j <=> x = y)`,
  REWRITE_TAC[ht_graph;ht_codes] THEN MESON_TAC[]);;

let HT_GRAPH_BOUND = prove
 (`!key nodes ks i x.
    ht_graph key nodes ks /\ nodes i (x:A) ==> 0 < i /\ i <= LENGTH ks`,
  REWRITE_TAC[ht_graph] THEN MESON_TAC[LT_0;HT_RECORD_BOUND;LE_SUC_LT]);;

let HT_GRAPH_KEY = prove
 (`!key nodes ks k (t:A) i.
    ht_codec key /\ ht_graph key nodes ks /\ key nodes k t ==>
    (nodes i t <=> ?j. i = SUC j /\ MEM (j,k) (ht_records ks))`,
  REWRITE_TAC[ht_graph;ht_codec] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`t:A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[];
    STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o SPECL [`j:num`;`k:int64`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]]);;

let ht_add_graph = new_definition
 `ht_add_graph (nodes:num->A->bool) id t = \i x. nodes i x \/ (i = id /\ x = t)`;;

let HT_GRAPH_ADD_KEY = prove
 (`!key nodes k (t:A) id u. ht_codec key /\ key nodes k t ==>
     key (ht_add_graph nodes id u) k t`,
  REWRITE_TAC[ht_codec;ht_add_graph] THEN MESON_TAC[]);;

let HT_GRAPH_ADD_CODES = prove
 (`!key nodes ks k t.
    ht_codec key /\ ht_graph key nodes ks /\ key nodes k (t:A) /\ ~MEM k ks ==>
    ht_codes (ht_add_graph nodes (SUC (LENGTH ks)) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. ~nodes (SUC (LENGTH (ks:int64 list))) (x:A)` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_graph key (nodes:num->A->bool) ks` THEN REWRITE_TAC[ht_graph] THEN
    MESON_TAC[HT_RECORD_BOUND;LT_REFL;SUC_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. ~nodes i (t:A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_KEY;HT_RECORD_KEY];ALL_TAC] THEN
  SUBGOAL_THEN `ht_codes (nodes:num->A->bool)` MP_TAC THENL
   [ASM_MESON_TAC[ht_graph];ALL_TAC] THEN
  REWRITE_TAC[ht_codes;ht_add_graph] THEN ASM_MESON_TAC[]);;


let HT_GRAPH_CONS = prove
 (`!key nodes ks k t.
    ht_codec key /\ ht_graph key nodes ks /\ key nodes k (t:A) /\ ~MEM k ks ==>
    ht_graph key (ht_add_graph nodes (SUC (LENGTH ks)) t) (CONS k ks)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    ASSUME_TAC (MATCH_MP HT_GRAPH_ADD_CODES th) THEN
    STRIP_ASSUME_TAC (REWRITE_RULE[ht_graph] th)) THEN
  REWRITE_TAC[ht_graph;HT_CANONICAL;ht_records;MEM;PAIR_EQ] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `t:A` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[ht_add_graph];MATCH_MP_TAC HT_GRAPH_ADD_KEY THEN ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`k':int64`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `t':A` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[ht_add_graph];MATCH_MP_TAC HT_GRAPH_ADD_KEY THEN ASM_REWRITE_TAC[]]];
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV) [ht_add_graph] THEN
    BETA_TAC THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM (MP_TAC o SPECL [`id:num`;`t':A`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`i:num`;`k':int64`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HT_GRAPH_ADD_KEY THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`LENGTH (ks:int64 list)`;`k:int64`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_GRAPH_ADD_KEY THEN ASM_REWRITE_TAC[]]]);;


let HT_GRAPH_INTERN = prove
 (`!key nodes ks hash cap k t ks' id.
    ht_codec key /\ ht_graph key nodes ks /\ key nodes k (t:A) /\
    ht_intern hash cap ks k = SOME(ks',id) ==>
    ?nodes'. ht_graph key nodes' ks' /\ nodes' id t /\
             (!i x. nodes i x ==> nodes' i x)`,
  REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;HT_ID_MISS] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[HT_OPTION_GUARD;option_INJ;PAIR_EQ] THEN STRIP_TAC THENL
   [EXISTS_TAC `ht_add_graph nodes (SUC (LENGTH (ks:int64 list))) (t:A)` THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[HT_GRAPH_CONS];
      REWRITE_TAC[ht_add_graph] THEN ASM_MESON_TAC[]];
    EXISTS_TAC `nodes:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HT_GRAPH_KEY;ht_graph;HT_ID_EXACT;HT_RECORD_KEY]]);;

let HT_GRAPH_INTERN_POST = prove
 (`!key nodes ks hash cap k t base tbl bins s.
    ht_codec key /\ ht_graph key nodes ks /\ key nodes k (t:A) /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s ==>
    (if val(read RAX s) = 0 then
       ~MEM k ks /\ LENGTH ks = cap /\ ht_dictionary hash cap base tbl bins ks s
     else
       ?ks' nodes'. ht_dictionary hash cap base tbl bins ks' s /\
             ht_graph key nodes' ks' /\ nodes' (val(read RAX s)) t /\
             LENGTH ks' = (if MEM k ks then LENGTH ks else SUC(LENGTH ks)) /\
             (!i x. nodes i x ==> nodes' i x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_canonical ks` ASSUME_TAC THENL [ASM_MESON_TAC[ht_graph];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPECL [`hash:int64->num`;`cap:num`;`ks:int64 list`;`k:int64`;
                  `base:int64`;`tbl:int64`;`bins:num`;`s:x86state`] HT_INTERN_POST) THEN
    ASM_REWRITE_TAC[ht_intern_contract] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?ks' id. ht_intern hash cap ks k = SOME(ks',id)`
    (X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `id:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s` THEN
    SPEC_TAC(`ht_intern hash cap ks k`,`p:(int64 list#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ht_intern_result] THEN
    ASM_MESON_TAC[VAL_WORD_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`key:(num->A->bool)->int64->A->bool`;
      `nodes:num->A->bool`;`ks:int64 list`;`hash:int64->num`;`cap:num`;
      `k:int64`;`t:A`;`ks':int64 list`;`id:num`] HT_GRAPH_INTERN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `nodes':num->A->bool`
    STRIP_ASSUME_TAC) THEN MAP_EVERY EXISTS_TAC [`ks':int64 list`;`nodes':num->A->bool`] THEN
  MP_TAC(SPECL [`hash:int64->num`;`cap:num`;`ks:int64 list`;`k:int64`;
                `ks':int64 list`;`id:num`] HT_INTERN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `id < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP HT_RECORD_BOUND) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(read RAX s) = id` SUBST1_TAC THENL
   [SUBGOAL_THEN `read RAX s = word id` SUBST1_TAC THENL
     [UNDISCH_TAC `ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s` THEN
      ASM_REWRITE_TAC[ht_intern_result] THEN MESON_TAC[];
      REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
    UNDISCH_TAC `ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s` THEN
    ASM_REWRITE_TAC[ht_intern_result;ht_dictionary] THEN ASM_MESON_TAC[HT_INTERN_LENGTH]]);;
