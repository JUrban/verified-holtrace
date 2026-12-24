(* Refine native abstraction payloads to the pure functional reader.
   Both binary constructors have the same calling convention and frame.
   Share the specifications, then prove each case for its own ELF bytes. *)
needs "../../proof/abs.ml";;
needs "../../proof/binder.ml";;

let ht_abs_goal th =
  let vs,body = strip_forall(concl th) in
  list_mk_forall(vs,subst
    [`ht_abs_mc`,`ht_combine_mc`;
     `ht_pack 3 i j`,`ht_pack 2 i j`;
     `ht_abs_decl fn arg ty`,
       `if Comb fn arg has_type ty then SOME (Comb fn arg) else NONE`;
     `~(ht_abs_decl fn arg ty = NONE)`,`Comb fn arg has_type ty`;
     `102`,`101`] body);;

let HT_ABS_TYPED = prove
 (ht_abs_goal HT_COMB_TYPED,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC (REWRITE_RULE[HT_DAG_GRAPH] th)) THEN
  SUBGOAL_THEN `welltyped arg` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_DAG_WT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (ts:int64 list) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `0 < y /\ 0 < i /\ i < 2 EXP 31 /\ j < 2 EXP 31 /\
                  f < 2 EXP 31 /\ x < 2 EXP 31 /\ y < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  MAP_EVERY (fun (t,u) ->
    MP_TAC(SPEC t num_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASSUME_TAC th THEN ASM_ARITH_TAC)
       (X_CHOOSE_THEN u SUBST_ALL_TAC))) [`i:num`,`m:num`;`y:num`,`l:num`] THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(read (memory :> bytes64 (word_add tybase (word(16*l)))) s = ht_pack 2 f x /\
     val(word_ushr (read (memory :> bytes64 (word_add base (word(16*m)))) s) 62) = 0
     <=> ~(ht_abs_decl fn arg ty = NONE))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HT_ABS_TYPE] THEN
    MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
         `SUC l`;`f:num`;`x:num`;`ty:type`;`typeof fn`;`typeof arg`;
         `tybase:int64`;`s:x86state`] HT_FUN_READ) THEN
    MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
         `ts:int64 list`;`SUC m`;`fn:term`;`ht_term_hash cap:int64->num`;`base:int64`;`s:x86state`]
          HT_VAR_READ) THEN
    ASM_REWRITE_TAC[SUC_SUB1] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `m < LENGTH (ts:int64 list) /\ l < LENGTH (ks:int64 list)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HT_GRAPH_BOUND;LE_SUC_LT];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALL;ALLPAIRS]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `nonoverlapping (word_sub stack (word 88):int64,88)
     (word_add tybase (word (16*l)):int64,8) /\
     nonoverlapping (word_sub stack (word 88):int64,88)
     (word_add base (word (16*m)):int64,8)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`bs:byte list`;`a:int64`;`tbl:int64`;`tys:int64 list`;`tb:int64`;
      `tms:int64 list`;`mb:int64`;`t:num`;`p:num`;`q:num`;`tybase:int64`;`m:num`;`j:num`;
      `f:num`;`x:num`;`l:num`;
      `read (memory :> bytes64 (word_add tybase (word(16*l)))) s`;
      `read (memory :> bytes64 (word_add base (word(16*m)))) s`;
      `base:int64`;`ts:int64 list`;`cap:num`;`heads:int64`;
      `pc:num`;`stack:int64`;`ra:int64`] HT_ABS_VALID) THEN
  ASM_REWRITE_TAC[ensures;ALL;ALLPAIRS] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[]);;

let HT_ABS_FRAME_ACCEPT = prove
 (ht_abs_goal HT_COMB_FRAME_ACCEPT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_comb_changes;SOME_FLAGS] THEN
  ASSUME_TAC(SPECL [`cap:num`;`ht_pack 3 i j`] HT_TERM_HASH_BOUND) THEN SUBSUMED_MAYCHANGE_TAC);;

let HT_ABS_UPDATE = prove
 (ht_abs_goal HT_COMB_UPDATE,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stack:int64`;`base:int64`;`cap:num`;`heads:int64`;`i:num`;`j:num`]
    HT_ABS_FRAME_ACCEPT) THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (lhand(concl th)) THEN REWRITE_TAC[th]) THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RDX s = word y /\
         ht_intern_result (ht_term_hash cap) ts base heads (2 EXP 28)
            (if ~(ht_abs_decl fn arg ty = NONE) then ht_intern (ht_term_hash cap) cap ts (ht_pack 3 i j) else NONE) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_DECL_OUTPUT THEN
    MAP_EVERY EXISTS_TAC [`ty:type`;`y:num`;`ht_pack 3 i j`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_ABS_KEY THEN
    MAP_EVERY EXISTS_TAC [`ts:int64 list`;`fn:term`;`arg:term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC (SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`] HT_ABS_TYPED) THEN
    MAP_EVERY EXISTS_TAC [`t:num`;`p:num`;`q:num`;`f:num`;`x:num`] THEN ASM_REWRITE_TAC[]]);;

let HT_ABS_MALFORMED = prove
 (ht_abs_goal HT_COMB_MALFORMED,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stack:int64`;`base:int64`;`cap:num`;`heads:int64`] HT_COMB_FRAME_REJECT) THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (lhand(concl th)) THEN REWRITE_TAC[th]) THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 /\
         ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ht_decl_post;VAL_WORD_0;ht_dictionary] THEN ASM_MESON_TAC[ht_dag];
    ALL_TAC] THEN
  ENSURES_PRECONDITION_TAC
    `\s. bytes_loaded s (word pc) ht_abs_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_arena tb tys s /\ ht_arena mb tms s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MESON_TAC[];MATCH_MP_TAC HT_ABS_INVALID THEN
    ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[ALL]]);;

let HT_ABS_DECLARATION = prove
 (ht_abs_goal HT_COMB_DECLARATION,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_ABS_PARSE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (us:type list) = LENGTH (tys:int64 list) /\
                LENGTH (vs:term list) = LENGTH (tms:int64 list)`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_MESON_TAC[ht_entries];ALL_TAC] THEN
  ASM_CASES_TAC `ht_read_args (LENGTH(tys:int64 list)) (LENGTH(tms:int64 list))
                              (MAP val (bs:byte list)) = NONE` THENL
   [ASM_REWRITE_TAC[ht_bind] THEN MATCH_MP_TAC HT_ABS_MALFORMED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t p q. ht_read_args (LENGTH(tys:int64 list)) (LENGTH(tms:int64 list))
                              (MAP val (bs:byte list)) = SOME(t,p,q)`
    (REPEAT_TCL CHOOSE_THEN ASSUME_TAC) THENL
   [UNDISCH_TAC `~(ht_read_args (LENGTH(tys:int64 list)) (LENGTH(tms:int64 list))
                              (MAP val (bs:byte list)) = NONE)` THEN
    SPEC_TAC (`ht_read_args (LENGTH(tys:int64 list)) (LENGTH(tms:int64 list))
                              (MAP val (bs:byte list))`,`r:(num#num#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`types:num->type->bool`;`nodes:num->term->bool`;
      `tys:int64 list`;`tms:int64 list`;`us:type list`;`vs:term list`;
      `MAP val (bs:byte list)`;`t:num`;`p:num`;`q:num`] HT_COMB_REFS) THEN
  ASM_REWRITE_TAC[ht_bind;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_ABS_UPDATE THEN
  MAP_EVERY EXISTS_TAC [`t:num`;`p:num`;`q:num`;`i:num`;`j:num`;`f:num`;`x:num`;`y:num`] THEN
  ASM_REWRITE_TAC[]);;
