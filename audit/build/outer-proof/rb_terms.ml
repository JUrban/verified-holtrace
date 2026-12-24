(* The operand of B must be an application to the binder itself. *)
needs "../outer-proof/rb.ml";;

let HT_ABS_WORD = prove
 (`!v b. ht_abs_word v b = ht_pack 3 (val v) (val b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_abs_word;ht_pack;WORD_ADD;WORD_MUL;WORD_VAL] THEN
  CONV_TAC WORD_RULE);;

let HT_VIEW_BOUND = prove
 (`!nb tb mb names types nodes s id t.
    ht_goal_graph nb tb mb names types nodes s /\ nodes id t ==> id < 2 EXP 31`,
  REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH] THEN MESON_TAC[HT_GRAPH_BOUND;LET_TRANS]);;

let HT_KEY_LAM = prove
 (`!names types nodes fn t v b u r.
    ht_codes nodes /\ nodes (val v) u /\ nodes (val b) r /\
    ht_key names types nodes fn t /\ fn = ht_abs_word v b /\
    val v < 2 EXP 31 /\ val b < 2 EXP 31 ==>
    ?x ty. t = Abs x ty r /\ u = Var x ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o CONJUNCT1 o MATCH_MP HT_KEY_FIELDS) THEN
  UNDISCH_THEN `fn = ht_abs_word v b` (SUBST1_TAC o REWRITE_RULE[HT_ABS_WORD]) THEN
  ASM_SIMP_TAC[HT_UNPACK;WORD_VAL;ARITH_RULE `3 < 4`] THEN
  STRUCT_CASES_TAC (SPEC `t:term` (cases "term")) THEN
  REWRITE_TAC[ht_shape;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_MESON_TAC[ht_codes]);;

let HT_BETA_EXACT = prove
 (`!nb tb mb names types nodes s id rhs t r red fn.
    ht_goal_graph nb tb mb names types nodes s /\ nodes (val id) t /\ nodes (val rhs) r /\
    read (memory :> bytes64 (ht_key_addr mb id)) s = red /\
    read (memory :> bytes64 (ht_key_addr mb (ht_hi31 red))) s = fn /\
    word_ushr red 62 = word 2 /\ fn = ht_abs_word (ht_lo31 red) rhs
    ==> ?x ty. t = Comb (Abs x ty r) (Var x ty) /\ ht_wt r`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let g,n,rr,rd,rf,tag,test = match CONJUNCTS th with
      | [a;b;c;d;e;f;h] -> a,b,c,d,e,f,h | _ -> failwith "beta" in
    let key = MATCH_MP HT_VIEW_KEY (CONJ g (CONJ n rd)) in
    let a = MATCH_MP HT_KEY_APP (CONJ key tag) in
    let bound m = MATCH_MP HT_VIEW_BOUND (CONJ g m) in
    X_CHOOSE_THEN `f:term` (X_CHOOSE_THEN `u:term` (fun parts ->
      let eq,children = CONJ_PAIR parts in
      let lam,arg = CONJ_PAIR children in
      let k = MATCH_MP HT_VIEW_KEY (CONJ g (CONJ lam rf)) in
      let result = MATCH_MP HT_KEY_LAM (end_itlist CONJ
        [MATCH_MP HT_VIEW_CODES g;arg;rr;k;test;bound arg;bound rr]) in
      ASSUME_TAC eq THEN STRIP_ASSUME_TAC result THEN
      MP_TAC(CONJUNCT1(REWRITE_RULE[ht_key] k)))) a) THEN
  ASM_REWRITE_TAC[ht_wt] THEN MESON_TAC[]);;

let HT_REFL_DIRECT = prove
 (`!t db. ht_wt (t === t) /\ typeof (t === t) = Bool ==>
       ht_direct (HRefl t) db [] (t === t)`,
  REWRITE_TAC[ht_direct;ht_emit_claim;HT_IMAGE_BASE;ht_local_list;MAP;PAIRWISE;ALL;HT_IMAGE_EQ] THEN
  REWRITE_TAC[equation;ht_wt] THEN MESON_TAC[]);;

let HT_BETA_DIRECT = prove
 (`!t r db. ht_wt (t === r) /\ typeof (t === r) = Bool /\
       (?x ty. t = Comb (Abs x ty r) (Var x ty) /\ ht_wt r) ==>
       ht_direct (HBeta t) db [] (t === r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_direct;ht_emit_claim;HT_IMAGE_BASE;ht_local_list;
      MAP;PAIRWISE;ALL;HT_IMAGE_EQ] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`x:string`;`ty:type`;`r:term`] THEN ASM_MESON_TAC[]);;

let HT_RB_DIRECT = prove
 (`!nb tb mb names types nodes s id lhs rhs t l r p op red fn db.
    ht_goal_graph nb tb mb names types nodes s /\ nodes (val id) t /\
    nodes (val lhs) l /\ nodes (val rhs) r /\
    ht_wt p /\ typeof p = Bool /\ p = (l === r) /\
    read (memory :> bytes64 (ht_key_addr mb id)) s = red /\
    read (memory :> bytes64 (ht_key_addr mb (ht_hi31 red))) s = fn /\
    ht_rb_test op id lhs rhs red fn
    ==> ht_direct (if op = word 82 then HRefl t else HBeta t) db [] p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_rb_test] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_VIEW_CODES) THEN
  SUBGOAL_THEN `l:term = t` ASSUME_TAC THENL [ASM_MESON_TAC[ht_codes];ALL_TAC] THEN
  ASM_CASES_TAC `op:int64 = word 82` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [SUBGOAL_THEN `r:term = t` ASSUME_TAC THENL [ASM_MESON_TAC[ht_codes];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_REFL_DIRECT THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BETA_DIRECT THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[];
      MATCH_MP_TAC (SPEC_ALL HT_BETA_EXACT) THEN ASM_REWRITE_TAC[]]]);;

let ht_rb_return_spec =
 `!pc stack ctx ra nb tb mb names types nodes op id lhs rhs t l r p db.
    nodes (val id) t /\ nodes (val lhs) l /\ nodes (val rhs) r /\
    ht_wt p /\ typeof p = Bool /\ p = (l === r) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_rb_mc /\ read RIP s = word(pc+214) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read (memory :> bytes64 (word_add ctx (word 152))) s = op /\
          read RDX s = mb /\ read R11 s = id /\ read R8 s = lhs /\ read R9 s = rhs /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_direct (if op = word 82 then HRefl t else HBeta t) db [] p))
     (MAYCHANGE [RIP;RSP;RAX;R8;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_RB_RETURN = prove
 (ht_rb_return_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?red fn.
       read (memory :> bytes64 (ht_key_addr mb id)) s = red /\
       read (memory :> bytes64 (ht_key_addr mb (ht_hi31 red))) s = fn` STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun i -> W(fun (_,w) -> EXISTS_TAC (lhand(el i (conjuncts (snd(strip_exists w))))))) [0;1] THEN REWRITE_TAC[];ALL_TAC] THEN
  HT_CHAIN_TAC (SPEC_ALL HT_RB_FINISH) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  MATCH_MP_TAC (SPECL [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`s:x86state`;`id:int64`;`lhs:int64`;
      `rhs:int64`;`t:term`;`l:term`;`r:term`;`l === r`;`op:int64`;`red:int64`;
      `fn:int64`;`db:(term list#term)list`] HT_RB_DIRECT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_RB_LOOKUP = prove
 (`!cells ends used tms db s slots types nodes ws n h p.
    ht_archive cells ends used tms (CONS (h,p) db) s /\ used < 2 EXP 64 /\
    LENGTH tms < 2 EXP 64 /\ ht_entries (ht_reference types nodes) tms ws /\
    ht_arena slots ws s /\ LENGTH db = n ==>
    ?start. ht_boundary ends n s = word start /\ ht_boundary ends (n+1) s = word used /\
      start < 2 EXP 64 /\
      (word used:int64 = word_add (word start) (word 1)
       ==> h = [] /\ ht_reference types nodes p (ht_claim_word cells slots start s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`cells:int64`;`ends:int64`;`used:num`;`tms:term list`;
    `CONS (h,p) (db:(term list#term)list)`;`s:x86state`;`slots:int64`;
    `types:num->type->bool`;`nodes:num->term->bool`;`ws:int64 list`;`n:num`;
    `h:term list`;`p:term`] HT_ARCHIVE_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_slot;LENGTH;LT;ARITH_RULE `SUC n - 1 - n = 0`;EL;HD];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `start:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[LENGTH;ASSUME `LENGTH (db:(term list#term)list) = n`] o
    CONJUNCT1 o REWRITE_RULE[ht_archive] o check (fun th -> fst(strip_comb(concl th)) = `ht_archive`)) THEN
  EXISTS_TAC `start:num` THEN REWRITE_TAC[ARITH_RULE `n+1 = SUC n`] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];ASM_MESON_TAC[];ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `word(start+LENGTH (h:term list)+1):int64 = word_add (word start) (word 1)`
    MP_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD_ASSOC;WORD_ADD;
     WORD_RULE `word_add a b:int64 = word_add a c <=> b = c`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN REWRITE_TAC[GSYM WORD_ADD;VAL_WORD;DIMINDEX_64] THEN
  SUBGOAL_THEN `LENGTH (h:term list) + 1 < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `1 < 2 EXP 64`;ARITH_RULE `n+1 = 1 <=> n = 0`;LENGTH_EQ_NIL] THEN
  DISCH_TAC THEN UNDISCH_TAC `ht_reference types nodes p (ht_claim_word cells slots (start + LENGTH (h:term list)) s)` THEN
  ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES]);;
