(* The lookup index is reconstructed in the current dictionaries.
   Previously checked equations are held by physical slot, even as the
   dictionaries and the universe of well-scoped terms grow. *)
needs "../outer-proof/opaque_symbol.ml";;
needs "../outer-proof/opaque_guard.ml";;

let ht_od_graph = new_definition
 `ht_od_graph ctx names types nodes s <=>
    (!i name. names (val i) name ==> ht_namekey names (ht_ex_read ctx 0 i s) name) /\
    (!i tm. nodes (val i) tm ==> ht_key names types nodes (ht_ex_read ctx 64 i s) tm)`;;

let HT_OD_GRAPH = prove
 (`!nb tb mb names types nodes ctx s.
    ht_goal_graph nb tb mb names types nodes s /\ read (memory :> bytes64 ctx) s = nb /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = mb
    ==> ht_od_graph ctx names types nodes s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_od_graph] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ht_goal_graph nb tb mb names types nodes s` THEN
    REWRITE_TAC[ht_goal_graph] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ht_ex_read;WORD_ADD_0] THEN
    MATCH_MP_TAC (ISPEC `ht_namekey` HT_GRAPH_FETCH) THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`i:int64`;`nb:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[HT_OG_VALID]]);;

let ht_od_suffix = new_definition
 `ht_od_suffix ctx i s =
    word_ushr (ht_ex_read ctx 0 (word_ushr (ht_ex_read ctx 64 i s) 31) s) 8`;;

let ht_od_type = new_definition
 `ht_od_type ctx i s = ht_lo31 (ht_ex_read ctx 64 i s)`;;

let ht_od_left = new_definition
 `ht_od_left ctx packed s =
    ht_lo31 (ht_ex_read ctx 64 (ht_hi31 (ht_ex_read ctx 64 (word_ushr packed 32) s)) s)`;;

let HT_OD_VARIABLE = prove
 (`!ctx names types nodes s i c name ty.
    ht_od_graph ctx names types nodes s /\ nodes (val i) (Var (CONS c name) ty) /\ ~(name = "")
    ==> names (val(ht_od_suffix ctx i s)) name /\ types (val(ht_od_type ctx i s)) ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_od_graph;ht_od_suffix;ht_od_type] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "name") (LABEL_TAC "term"))
     (CONJUNCTS_THEN2 (LABEL_TAC "node") ASSUME_TAC)) THEN
  REMOVE_THEN "term" (fun t -> REMOVE_THEN "node" (fun n ->
    MP_TAC(MATCH_MP HT_KEY_FIELDS (MP (SPECL [`i:int64`;`Var (CONS c name) ty`] t) n)))) THEN
  REWRITE_TAC[ht_shape] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(names:num->string->bool) (val(word_ushr (ht_ex_read ctx 64 i s) 31)) (CONS c name)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES];ALL_TAC] THEN
  REMOVE_THEN "name" (fun th -> FIRST_ASSUM(fun h ->
     MP_TAC(MP (SPECL [`word_ushr (ht_ex_read ctx 64 i s) 31`;`CONS c name:string`] th) h))) THEN
  REWRITE_TAC[ht_namekey;CONS_11;ht_suffix] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HT_EX_CHAR;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `i < 2 EXP 31 ==> i < 2 EXP 64`] THEN
  ASM_MESON_TAC[]);;

let HT_OD_COMB = prove
 (`!ctx names types nodes s i f x.
    ht_od_graph ctx names types nodes s /\ nodes (val i) (Comb f x)
    ==> nodes (val(ht_hi31 (ht_ex_read ctx 64 i s))) f /\
        nodes (val(ht_lo31 (ht_ex_read ctx 64 i s))) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_od_graph] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "term"))
     (LABEL_TAC "node")) THEN
  REMOVE_THEN "term" (fun t -> REMOVE_THEN "node" (fun n ->
    MP_TAC(MATCH_MP HT_KEY_FIELDS (MP (SPECL [`i:int64`;`Comb f x`] t) n)))) THEN
  REWRITE_TAC[ht_shape] THEN MESON_TAC[]);;

let HT_OD_LEFT = prove
 (`!ctx names types nodes s packed x rhs.
    ht_od_graph ctx names types nodes s /\ nodes (val(word_ushr packed 32)) (x === rhs)
    ==> nodes (val(ht_od_left ctx packed s)) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[equation;ht_od_left] THEN
  DISCH_THEN(fun h -> MATCH_ACCEPT_TAC(CONJUNCT2(MATCH_MP HT_OD_COMB
      (CONJ (CONJUNCT1 h) (CONJUNCT1 (MATCH_MP HT_OD_COMB h)))))));;

let HT_OD_EQUATION = prove
 (`!ctx names types nodes s packed name rhs.
    ht_od_graph ctx names types nodes s /\
    nodes (val(word_ushr packed 32)) (Var (ht_user name) (typeof rhs) === rhs) /\ ~(name = "")
    ==> names (val(ht_od_suffix ctx (ht_od_left ctx packed s) s)) name /\
        types (val(ht_od_type ctx (ht_od_left ctx packed s) s)) (typeof rhs)`,
  REWRITE_TAC[ht_user] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun h ->
    let graph,rest = CONJ_PAIR h in
    let node,ne = CONJ_PAIR rest in
    MATCH_ACCEPT_TAC (MATCH_MP HT_OD_VARIABLE
       (CONJ graph (CONJ (MATCH_MP HT_OD_LEFT (CONJ graph node)) ne)))));;

let ht_od_symbol_spec =
 `!pc ctx stack ra names types nodes i name ty.
    ~(name = "") /\ nodes (val i) (Var (ht_const name) ty) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RBX s = ctx /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RIP s = word(pc+348) /\ read RAX s = i /\ ht_od_graph ctx names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          names (val(read RAX s)) name /\ types (val(read RSI s)) ty)
     ht_od_frame`;;

let ht_od_equation_spec =
 `!pc ctx stack ra names types nodes packed name rhs.
    ~(name = "") /\ nodes (val(word_ushr packed 32)) (Var (ht_user name) (typeof rhs) === rhs) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RBX s = ctx /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RIP s = word(pc+304) /\ read RAX s = packed /\ ht_od_graph ctx names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          names (val(read RAX s)) name /\ types (val(read RSI s)) (typeof rhs))
     ht_od_frame`;;

let ht_od_read_tac lhs =
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let i = if lhs then `ht_od_left ctx packed s` else `i:int64` in
  let k = mk_comb(mk_comb(`ht_ex_read ctx 64`,i),`s:x86state`) in
  let w = vsubst[k,`k:int64`] `ht_ex_read ctx 0 (word_ushr k 31) s` in
  let roots = if lhs then
    [`packed:int64`;`ht_ex_read ctx 64 (word_ushr packed 32) s`;
     `ht_ex_read ctx 64 (ht_hi31 (ht_ex_read ctx 64 (word_ushr packed 32) s)) s`]
    else [i] in
  HT_CHAIN_TAC(SPECL ([`pc:num`;`ctx:int64`;`stack:int64`;`ra:int64`;
    `read (memory :> bytes64 (word_add ctx (word 64))) s`;`read (memory :> bytes64 ctx) s`] @
    roots @ [k;w]) (if lhs then HT_OD_LHS_RAW else HT_OD_SYMBOL_RAW)) THENL
   [ASM_REWRITE_TAC[ht_ex_read;ht_od_left;WORD_ADD_0];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[GSYM ht_od_type;GSYM ht_od_suffix] THEN
  (if lhs then
     MP_TAC(SPECL [`ctx:int64`;`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `s:x86state`;`packed:int64`;`name:string`;`rhs:term`] HT_OD_EQUATION)
   else
     RULE_ASSUM_TAC (REWRITE_RULE[ht_const]) THEN
     MP_TAC(SPECL [`ctx:int64`;`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `s:x86state`;`i:int64`;`HD "c"`;`name:string`;`ty:type`] HT_OD_VARIABLE)) THEN
  ASM_REWRITE_TAC[];;

let HT_OD_SYMBOL = prove(ht_od_symbol_spec,ht_od_read_tac false);;
let HT_OD_INTRO = prove(ht_od_equation_spec,ht_od_read_tac true);;
