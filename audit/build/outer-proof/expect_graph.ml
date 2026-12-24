(* The abstract stack is a prefix traversal of a typed graph. Its
   remaining token stream concatenates the streams of the pending roots. *)
needs "../outer-proof/expect_route.ml";;

let ht_ex_ref = new_definition
 `ht_ex_ref names types nodes (d:num,i:int64) xs <=>
    val i < 2 EXP 32 /\
    ((d = 0 /\ ?x. names (val i) x /\ xs = ht_expected_name x) \/
     (d = 32 /\ ?ty. types (val i) ty /\ xs = ht_expected_type ty) \/
     (d = 64 /\ ?t. nodes (val i) t /\ xs = ht_expected_term t))`;;

let ht_ex_refs = new_recursive_definition list_RECURSION
 `(ht_ex_refs names types nodes [] xs <=> xs = []) /\
  (ht_ex_refs names types nodes (CONS h t) xs <=>
     ?ys zs. xs = APPEND ys zs /\ ht_ex_ref names types nodes h ys /\
             ht_ex_refs names types nodes t zs)`;;

let HT_EX_REF_WORD = prove
 (`!n. n < 2 EXP 31 ==> val (word n:int64) < 2 EXP 32 /\ val(word n:int64) = n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
  DISCH_TAC THEN SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC);;

let HT_EX_REF_NAME = prove
 (`!names types nodes i x. i < 2 EXP 31 /\ names i x ==>
   ht_ex_ref names types nodes (0,word i) (ht_expected_name x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_ref;ARITH_EQ] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HT_EX_REF_WORD] THEN ASM_MESON_TAC[]);;

let HT_EX_REF_TYPE = prove
 (`!names types nodes i x. i < 2 EXP 31 /\ types i x ==>
   ht_ex_ref names types nodes (32,word i) (ht_expected_type x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_ref;ARITH_EQ] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HT_EX_REF_WORD] THEN ASM_MESON_TAC[]);;

let HT_EX_REF_TERM = prove
 (`!names types nodes i x. i < 2 EXP 31 /\ nodes i x ==>
   ht_ex_ref names types nodes (64,word i) (ht_expected_term x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_ref;ARITH_EQ] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HT_EX_REF_WORD] THEN ASM_MESON_TAC[]);;

let ht_ex_expand = new_definition
 `ht_ex_expand pc names types nodes d k xs <=>
   ?n kids tail. xs = CONS n tail /\ ht_ex_map pc d k n kids /\
                 ht_ex_refs names types nodes kids tail`;;

let HT_EX_LEAF = prove
 (`!pc names types nodes d k n. ht_ex_map pc d k n [] ==>
    ht_ex_expand pc names types nodes d k [n]`,
  REWRITE_TAC[ht_ex_expand] THEN MESON_TAC[ht_ex_refs]);;

let HT_EX_ONE = prove
 (`!pc names types nodes d k n h xs. ht_ex_map pc d k n [h] /\
    ht_ex_ref names types nodes h xs ==>
    ht_ex_expand pc names types nodes d k (CONS n xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_expand] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`[h:num#int64]`;`xs:num list`] THEN
  ASM_REWRITE_TAC[ht_ex_refs] THEN MAP_EVERY EXISTS_TAC [`xs:num list`;`[]:num list`] THEN
  ASM_REWRITE_TAC[APPEND_NIL]);;

let HT_EX_TWO = prove
 (`!pc names types nodes d k n h j xs ys. ht_ex_map pc d k n [h;j] /\
    ht_ex_ref names types nodes h xs /\ ht_ex_ref names types nodes j ys ==>
    ht_ex_expand pc names types nodes d k (CONS n (APPEND xs ys))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_expand] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`[h:num#int64;j]`;`APPEND xs ys:num list`] THEN
  ASM_REWRITE_TAC[ht_ex_refs] THEN MAP_EVERY EXISTS_TAC [`xs:num list`;`ys:num list`] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`ys:num list`;`[]:num list`] THEN
  ASM_REWRITE_TAC[APPEND_NIL]);;
let HT_EX_EXPAND_NAME = prove
 (`!pc names types nodes k x. ht_namekey names k x ==>
   ht_ex_expand pc names types nodes 0 k (ht_expected_name x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_namekey;ht_suffix] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_expected_name] THENL
   [MATCH_MP_TAC HT_EX_LEAF THEN REWRITE_TAC[HT_EX_LAST];
    MATCH_MP_TAC HT_EX_ONE THEN EXISTS_TAC `0,word i:int64` THEN
    ASM_SIMP_TAC[HT_EX_MORE;HT_EX_REF_NAME]]);;

let HT_EX_EXPAND_TYPE = prove
 (`!pc names types nodes k ty. ht_tykey names types k ty ==>
   ht_ex_expand pc names types nodes 32 k (ht_expected_type ty)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `ty:type` (cases "type")) THEN
  REWRITE_TAC[ht_tykey;ht_tyshape] THEN
  DISCH_THEN(X_CHOOSE_THEN `tag:num` (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN ASM_REWRITE_TAC[ht_expected_type] THENL
   [MATCH_MP_TAC HT_EX_ONE THEN EXISTS_TAC `0,word i:int64` THEN
    ASM_SIMP_TAC[HT_EX_TYVAR;HT_EX_REF_NAME];
    MATCH_MP_TAC HT_EX_LEAF THEN REWRITE_TAC[HT_EX_BOOL];
    MATCH_MP_TAC HT_EX_LEAF THEN REWRITE_TAC[HT_EX_IND];
    MATCH_MP_TAC HT_EX_TWO THEN MAP_EVERY EXISTS_TAC [`32,word i:int64`;`32,word j:int64`] THEN
    ASM_SIMP_TAC[HT_EX_FUN;HT_EX_REF_TYPE]]);;

let HT_EX_EXPAND_TERM = prove
 (`!pc names types nodes k t. ht_key names types nodes k t ==>
   ht_ex_expand pc names types nodes 64 k (ht_expected_term t)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `t:term` (cases "term")) THEN
  REWRITE_TAC[ht_key;ht_shape] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `tag:num`
     (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)))) THEN ASM_REWRITE_TAC[ht_expected_term] THENL
   [MATCH_MP_TAC HT_EX_TWO THEN MAP_EVERY EXISTS_TAC [`0,word i:int64`;`32,word j:int64`] THEN
    ASM_SIMP_TAC[HT_EX_VAR;HT_EX_REF_NAME;HT_EX_REF_TYPE];
    MATCH_MP_TAC HT_EX_ONE THEN EXISTS_TAC `32,word j:int64` THEN
    ASM_SIMP_TAC[HT_EX_EQUAL;HT_EX_REF_TYPE];
    MATCH_MP_TAC HT_EX_ONE THEN EXISTS_TAC `32,word j:int64` THEN
    ASM_SIMP_TAC[HT_EX_SELECT;HT_EX_REF_TYPE];
    MATCH_MP_TAC HT_EX_TWO THEN MAP_EVERY EXISTS_TAC [`64,word i:int64`;`64,word j:int64`] THEN
    ASM_SIMP_TAC[HT_EX_COMB;HT_EX_REF_TERM];
    SUBGOAL_THEN `CONS 512 (APPEND (ht_expected_name a0)
      (APPEND (ht_expected_type a1) (ht_expected_term a2))) =
      APPEND (ht_expected_term (Var a0 a1)) (ht_expected_term a2)` SUBST1_TAC THENL
     [REWRITE_TAC[ht_expected_term;APPEND;APPEND_ASSOC];ALL_TAC] THEN
    MATCH_MP_TAC HT_EX_TWO THEN MAP_EVERY EXISTS_TAC [`64,word i:int64`;`64,word j:int64`] THEN
    ASM_SIMP_TAC[HT_EX_ABS;HT_EX_REF_TERM]]);;

let ht_ex_read = new_definition
 `ht_ex_read ctx d i s = read (memory :> bytes64
     (ht_key_addr (read (memory :> bytes64 (word_add ctx (word d))) s) i)) s`;;

let ht_ex_graph = new_definition
 `ht_ex_graph ctx names types nodes s <=>
    !pc d i xs. ht_ex_ref names types nodes (d,i) xs ==>
      ht_ex_expand pc names types nodes d (ht_ex_read ctx d i s) xs`;;

let HT_EX_GRAPH = prove
 (`!ctx nb tb mb names types nodes s.
    read (memory :> bytes64 ctx) s = nb /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
    ht_goal_graph nb tb mb names types nodes s ==>
    ht_ex_graph ctx names types nodes s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH;ht_ex_graph;ht_ex_ref] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_ex_read;WORD_ADD_0] THENL
   [MATCH_MP_TAC HT_EX_EXPAND_NAME;
    MATCH_MP_TAC HT_EX_EXPAND_TYPE;
    MATCH_MP_TAC HT_EX_EXPAND_TERM] THEN
  MATCH_MP_TAC HT_GRAPH_FETCH THEN ASM_MESON_TAC[]);;
