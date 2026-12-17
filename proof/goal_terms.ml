(* Invert a successful literal target comparison. *)
needs "../../proof/goal_code.ml";;

let HT_LO31 = prove
 (`!k. val(ht_lo31 k) = val k MOD 2 EXP 31`,
  REWRITE_TAC[ht_lo31;ARITH_RULE `2147483647 = 2 EXP 31 - 1`] THEN
  SIMP_TAC[VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_64;ARITH_RULE `32 <= 64`;
           VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN;DIMINDEX_32;MOD_MOD_EXP_MIN;ARITH_RULE `MIN 32 31 = 31`]);;

let HT_UNPACK = prove
 (`!tag a b. tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 ==>
     word_ushr (ht_pack tag a b) 62 = word tag /\
     word_ushr (ht_pack tag a b) 31 = word(tag * 2 EXP 31 + a) /\
     ht_hi31 (ht_pack tag a b) = word a /\ ht_lo31 (ht_pack tag a b) = word b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tag < 2 EXP 64 /\ tag * 2 EXP 31 + a < 2 EXP 64 /\
                a < 2 EXP 64 /\ b < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VAL_EQ;ht_hi31;HT_LO31;VAL_WORD_USHR;HT_PACK_VAL;
               VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  SUBGOAL_THEN `(tag * 2 EXP 62 + a * 2 EXP 31 + b) DIV 2 EXP 31 =
                tag * 2 EXP 31 + a` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `b:num` THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `a * 2 EXP 31 + b`;
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `tag:num`;
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `tag * 2 EXP 31 + a`] THEN ASM_ARITH_TAC);;

let HT_KEY_ADDR = prove
 (`!base i. 0 < i ==> ht_key_addr base (word i) = word_add base (word(16*(i-1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_key_addr;MULT_CLAUSES;WORD_VAL] THEN
  ASM_SIMP_TAC[WORD_SUB2;ARITH_RULE `0 < n ==> 1 <= n`] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_SHL;VAL_WORD;DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MULT_RMOD;ARITH_RULE `2 EXP 4 = 16`]);;

let HT_KEY_FIELDS = prove
 (`!names types nodes k t. ht_key names types nodes k t ==>
    ht_shape names types nodes t (val(word_ushr k 62)) (val(ht_hi31 k)) (val(ht_lo31 k)) /\
    val (word_ushr k 31) = val(word_ushr k 62) * 2 EXP 31 + val(ht_hi31 k) /\
    val(ht_hi31 k) < 2 EXP 31 /\ val(ht_lo31 k) < 2 EXP 31`,
  REWRITE_TAC[ht_key] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tag < 2 EXP 64 /\ tag * 2 EXP 31 + a < 2 EXP 64 /\
                a < 2 EXP 64 /\ b < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[HT_UNPACK;VAL_WORD;DIMINDEX_64;MOD_LT]]);;

let HT_KEY_APP = prove
 (`!names types nodes k t. ht_key names types nodes k t /\ word_ushr k 62 = word 2
    ==> ?u v. t = Comb u v /\ nodes (val(ht_hi31 k)) u /\ nodes (val(ht_lo31 k)) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o CONJUNCT1 o MATCH_MP HT_KEY_FIELDS) THEN
  STRUCT_CASES_TAC (SPEC `t:term` (cases "term")) THEN ASM_REWRITE_TAC[ht_shape;VAL_WORD;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let HT_KEY_VAR = prove
 (`!names types nodes k t. ht_key names types nodes k t /\ word_ushr k 62 = word 0
    ==> ?x ty. t = Var x ty /\ names (val(word_ushr k 31)) x /\ types (val(ht_lo31 k)) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o MATCH_MP HT_KEY_FIELDS) THEN
  STRUCT_CASES_TAC (SPEC `t:term` (cases "term")) THEN
  ASM_REWRITE_TAC[ht_shape;VAL_WORD_0;MULT_CLAUSES;ADD_CLAUSES;ARITH_EQ] THEN MESON_TAC[]);;

let HT_KEY_EQUAL = prove
 (`!names types nodes k t.
    ht_key names types nodes k t /\ word_ushr k 31 = word 2147483648
    ==> ?ty. t = Equal ty /\ types (val(ht_lo31 k)) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o MATCH_MP HT_KEY_FIELDS) THEN
  ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `val(word_ushr (k:int64) 62) = 1 /\ val(ht_hi31 k) = 0` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `val(word_ushr (k:int64) 62) = 0` THEN ASM_ARITH_TAC;ALL_TAC] THEN
  STRUCT_CASES_TAC (SPEC `t:term` (cases "term")) THEN ASM_REWRITE_TAC[ht_shape;ARITH_EQ] THEN
  MESON_TAC[]);;

let HT_KEY_BOOL = prove
 (`!names types ty. ht_tykey names types (word 0) ty ==> ty = Bool`,
  REWRITE_TAC[ht_tykey] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tag = 0 /\ a = 0 /\ b = 0` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`tag:num`;`a:num`;`b:num`] HT_PACK_VAL) THEN
    REWRITE_TAC[GSYM (ASSUME `word 0:int64 = ht_pack tag a b`);VAL_WORD_0] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;ALL_TAC] THEN
  MP_TAC (ASSUME `ht_tyshape names types ty tag a b`) THEN
  STRUCT_CASES_TAC (SPEC `ty:type` (cases "type")) THEN ASM_REWRITE_TAC[ht_tyshape;ARITH_EQ]);;

let HT_KEY_P = prove
 (`!names x. ht_namekey names (word 112) x ==> x = "p"`,
  REWRITE_TAC[ht_namekey] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_symbol_key 0 (ht_ascii (HD "p")) = word 112` ASSUME_TAC THENL
   [REWRITE_TAC[ht_symbol_key;HD;ht_ascii] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  SUBGOAL_THEN `i = 0 /\ c = HD "p"` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SYMBOL_KEY_INJ THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  UNDISCH_TAC `ht_suffix names i cs` THEN ASM_REWRITE_TAC[ht_suffix;HD] THEN SIMP_TAC[]);;

let HT_IDENTITY_PACK = prove
 (`!i. ht_identity_key (word i) = ht_pack 3 i i`,
  GEN_TAC THEN REWRITE_TAC[ht_identity_key;ht_pack;WORD_ADD;WORD_MUL] THEN CONV_TAC WORD_RULE);;

let HT_KEY_IDENTITY = prove
 (`!names types nodes k t v x ty. ht_codes nodes /\ nodes (val v) (Var x ty) /\
     ht_key names types nodes k t /\ k = ht_identity_key v /\ val v < 2 EXP 31
     ==> t = Abs x ty (Var x ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o CONJUNCT1 o MATCH_MP HT_KEY_FIELDS) THEN
  SUBGOAL_THEN `k:int64 = ht_pack 3 (val (v:int64)) (val v)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM HT_IDENTITY_PACK;WORD_VAL];ALL_TAC] THEN
  UNDISCH_THEN `k = ht_identity_key v` (K ALL_TAC) THEN
  ASM_SIMP_TAC[HT_UNPACK;WORD_VAL;ARITH_RULE `3 < 4`] THEN
  STRUCT_CASES_TAC (SPEC `t:term` (cases "term")) THEN
  REWRITE_TAC[ht_shape;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(CONJUNCTS_THEN (fun th ->
    let uniq = CONJUNCT1(REWRITE_RULE[ht_codes] (ASSUME `ht_codes (nodes:num->term->bool)`)) in
    ASSUME_TAC(MATCH_MP uniq (CONJ th (ASSUME `(nodes:num->term->bool) (val (v:int64)) (Var x ty)`))))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[term_INJ]) THEN ASM_MESON_TAC[]);;

let HT_GRAPH_FETCH = prove
 (`!key nodes ks v x base s k.
    ht_graph key nodes ks /\ ht_storage ht_hash ks base s /\
    nodes (val v) x /\ read (memory :> bytes64 (ht_key_addr base v)) s = k
    ==> key nodes k x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "graph")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "node") (SUBST1_TAC o SYM)))) THEN
  USE_THEN "graph" (fun g -> USE_THEN "node" (fun n ->
    let pos = CONJUNCT1 (MATCH_MP HT_GRAPH_BOUND (CONJ g n)) in
    REWRITE_TAC[REWRITE_RULE[WORD_VAL] (MATCH_MP HT_KEY_ADDR pos)] THEN
    STRIP_ASSUME_TAC (MATCH_MP (last (CONJUNCTS (REWRITE_RULE[ht_graph] g))) n))) THEN
  ASM_REWRITE_TAC[SUC_SUB1] THEN ASM_MESON_TAC[HT_RECORD_READ]);;

let ht_goal_graph = new_definition
 `ht_goal_graph nb tb mb names types nodes s <=>
    ?ns ks ts. ht_graph ht_namekey names ns /\
       ht_graph (ht_tykey names) types ks /\ ht_dag names types nodes ts /\
       LENGTH ks < 2 EXP 31 /\ LENGTH ts < 2 EXP 31 /\
       ht_storage ht_hash ns nb s /\ ht_storage ht_hash ks tb s /\
       ht_storage ht_hash ts mb s`;;

let HT_GOAL_ROOT = prove
 (`!nb tb mb names types nodes s p packed.
     ht_goal_graph nb tb mb names types nodes s /\ ht_reference types nodes p packed ==>
     nodes (val(word_ushr packed 32)) p`,
  REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH;ht_reference] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < 2 EXP 31 /\ f < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `i < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[HT_REF_HALVES;VAL_WORD;DIMINDEX_64;MOD_LT]]);;

let ht_goal_exact_spec =
 `!nb tb mb names types nodes s p packed outer inner eqk tyk vk nk red fn.
    ht_goal_graph nb tb mb names types nodes s /\ ht_reference types nodes p packed /\
    ht_goal_reads nb tb mb packed outer inner eqk tyk vk nk red fn s /\
    ht_goal_test outer inner eqk tyk vk nk red fn ==>
    p = (Comb (Abs "p" Bool (Var "p" Bool)) (Var "p" Bool) === Var "p" Bool)`;;

let HT_GOAL_EXACT = prove
 (ht_goal_exact_spec,
  let rec labels = function
    | [] -> failwith "no label"
    | [a] -> LABEL_TAC a
    | a::r -> CONJUNCTS_THEN2 (LABEL_TAC a) (labels r) in
  let fetch from link slot test decode act =
    W(fun (asl,_) ->
      let get n = assoc n asl in
      let key = MATCH_MP HT_GRAPH_FETCH (end_itlist CONJ
        [get(from^"Graph");get(from^"Store");get link;get slot]) in
      act (MATCH_MP decode (CONJ key (get test)))) in
  let branch a b =
    let l = mk_var(a,`:term`) and r = mk_var(b,`:term`) in
    X_CHOOSE_THEN l (X_CHOOSE_THEN r (labels [a^"App";a;b])) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let graph,tail = CONJ_PAIR th in
    let root,lasts = CONJ_PAIR tail in
    LABEL_TAC "root" (MATCH_MP HT_GOAL_ROOT (CONJ graph root)) THEN
    MP_TAC(REWRITE_RULE[ht_goal_graph;HT_DAG_GRAPH;GSYM CONJ_ASSOC] graph) THEN
    labels ["o";"i";"e";"b";"v";"n";"r";"f"]
      (REWRITE_RULE[ht_goal_reads] (CONJUNCT1 lasts)) THEN
    labels ["outer";"inner";"equal";"bool";"variable";"type";"name";"redex";"arg";"abs"]
      (REWRITE_RULE[ht_goal_test] (CONJUNCT2 lasts))) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (labels ["nGraph";"bGraph";"names";"types";"mGraph";
    "tys";"tms";"nStore";"bStore";"mStore"])) THEN
  fetch "m" "root" "o" "outer" HT_KEY_APP (branch "partial" "rhs") THEN
  fetch "m" "partial" "i" "inner" HT_KEY_APP (branch "prim" "lhs") THEN
  fetch "m" "prim" "e" "equal" HT_KEY_EQUAL
    (X_CHOOSE_THEN `ty:type` (labels ["primEq";"eqTy"])) THEN
  fetch "m" "rhs" "v" "variable" HT_KEY_VAR
    (X_CHOOSE_THEN `x:string` (X_CHOOSE_THEN `ty':type` (labels ["rhsVar";"sym";"varTy"]))) THEN
  fetch "m" "lhs" "r" "redex" HT_KEY_APP (branch "lam" "argTerm") THEN
  W(fun (asl,_) ->
    let get n = assoc n asl in
    let fetch from link slot = MATCH_MP HT_GRAPH_FETCH (end_itlist CONJ
      [get(from^"Graph");get(from^"Store");get link;get slot]) in
    let uniq = CONJUNCT1 o REWRITE_RULE[ht_codes] in
    let codes = CONJUNCT1(REWRITE_RULE[ht_graph] (get "mGraph")) in
    let bool = MATCH_MP HT_KEY_BOOL
      (REWRITE_RULE[get "bool"] (fetch "b" "eqTy" "b")) in
    let name = MATCH_MP HT_KEY_P
      (REWRITE_RULE[get "name"] (fetch "n" "sym" "n")) in
    let ty = MATCH_MP (uniq (get "types"))
       (CONJ (REWRITE_RULE[get "type"] (get "varTy")) (get "eqTy")) in
    let arg = MATCH_MP (uniq codes)
       (CONJ (REWRITE_RULE[get "arg"] (get "argTerm")) (get "rhs")) in
    let small = last(CONJUNCTS (MATCH_MP HT_KEY_FIELDS (fetch "m" "root" "o"))) in
    let abs = MATCH_MP HT_KEY_IDENTITY (end_itlist CONJ
      [codes;REWRITE_RULE[get "rhsVar"] (get "rhs");fetch "m" "lam" "f";get "abs";small]) in
    ASM_REWRITE_TAC[bool;name;ty;arg;abs;equation;typeof;codomain]));;
