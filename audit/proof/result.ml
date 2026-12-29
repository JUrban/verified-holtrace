(* The number of distinct terms follows from the ID returned by the
   interner. Hits preserve the count, misses advance it by exactly one. *)
needs "../../proof/apply.ml";;

let HT_INTERN_MAX = prove
 (`!hash cap ks k base tbl bins s.
    LENGTH ks < 2 EXP 31 /\
    ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s /\
    ~(val(read RAX s) = 0)
    ==> MAX (LENGTH ks) (val(read RAX s)) =
         (if MEM k ks then LENGTH ks else SUC(LENGTH ks))`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`hash:int64->num`;`ks:int64 list`;`k:int64`] HT_ID_BOUND) THEN
  REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;HT_ID_MISS] THEN
  ASM_CASES_TAC `MEM (k:int64) ks` THEN ASM_REWRITE_TAC[] THEN
  TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_intern_result;VAL_WORD_0] THEN
  REPEAT STRIP_TAC THEN TRY (UNDISCH_TAC `~(val(read RAX s) = 0)` THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN NO_TAC) THEN ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 31 ==> SUC n < 2 EXP 64`;
       ARITH_RULE `x <= n ==> n < 2 EXP 31 ==> x < 2 EXP 64`] THEN ASM_ARITH_TAC);;

let ht_decl_post = new_definition
 `ht_decl_post names types nodes ts result cap base heads s <=>
    (if val(read RAX s) = 0 then
       (result = NONE \/ LENGTH ts = cap) /\
       ht_dictionary (ht_term_hash cap) cap base heads (2 EXP 28) ts s
     else
       ?tm ts' nodes'. result = SOME tm /\
         ht_dictionary (ht_term_hash cap) cap base heads (2 EXP 28) ts' s /\
         ht_dag names types nodes' ts' /\ nodes' (val(read RAX s)) tm /\
         types (val(read RDX s)) (typeof tm) /\
         (!i x. nodes i x ==> nodes' i x) /\
         val(read RDX s) < 2 EXP 31 /\
         LENGTH ts' = MAX (LENGTH ts) (val(read RAX s)))`;;

let HT_DECL_OUTPUT = prove
 (`!names types nodes ts ty y r k base heads cap s.
    ht_dag names types nodes ts /\ types y ty /\ y < 2 EXP 31 /\
    (!tm. r = SOME tm ==> tm has_type ty /\ ht_key names types nodes k tm) /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\ read RDX s = word y /\
    ht_intern_result (ht_term_hash cap) ts base heads (2 EXP 28)
       (if ~(r = NONE) then ht_intern (ht_term_hash cap) cap ts k else NONE) s
    ==> ht_decl_post names types nodes ts r cap base heads s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(read RDX s) = y` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `r:term option = NONE` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `r:term option = NONE`;ht_intern_result]) THEN
    ASM_REWRITE_TAC[ASSUME `r:term option = NONE`;ht_decl_post;VAL_WORD_0;ht_dictionary] THEN ASM_MESON_TAC[ht_dag];
    ALL_TAC] THEN
  SUBGOAL_THEN `?tm. r = SOME (tm:term)` (X_CHOOSE_TAC `tm:term`) THENL
   [UNDISCH_TAC `~(r:term option = NONE)` THEN SPEC_TAC (`r:term option`,`r:term option`) THEN
    MATCH_MP_TAC option_INDUCT THEN MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `tm:term`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `ts:int64 list`;`ht_term_hash cap:int64->num`;`cap:num`;`k:int64`;`tm:term`;
      `base:int64`;`heads:int64`;`2 EXP 28`;`s:x86state`] HT_DAG_INTERN_POST) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(r:term option = NONE)`]) THEN
  ASM_REWRITE_TAC[ht_decl_post] THEN
  ASM_CASES_TAC `val(read RAX s) = 0` THEN ASM_REWRITE_TAC[] THENL
   [MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAX (LENGTH (ts:int64 list)) (val(read RAX s)) =
      (if MEM k ts then LENGTH ts else SUC(LENGTH ts))` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_INTERN_MAX THEN
    MAP_EVERY EXISTS_TAC [`ht_term_hash cap:int64->num`;`cap:num`;`base:int64`;`heads:int64`;`2 EXP 28`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC `tm:term` THEN
  MAP_EVERY EXISTS_TAC [`ks':int64 list`;`nodes':num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[WELLTYPED_LEMMA]);;
