(* A free leaf points to a named term. Both named keys must be
   variables and have the same interned name. *)
needs "../outer-proof/ttype.ml";;

let HT_TM_NFIELDS = prove
 (`!names types named x t. ht_key names types named x t ==>
    ht_shape names types named t (val(word_ushr x 62)) (val(ht_hi31 x)) (val(ht_lo31 x))`,
  REWRITE_TAC[ht_key] THEN REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `tag:num` (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))))) THEN
  SUBGOAL_THEN `tag < 2 EXP 64 /\ a < 2 EXP 64 /\ b < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[HT_UNPACK;VAL_WORD;DIMINDEX_64;MOD_LT]]);;

let HT_TM_VSHAPE = prove
 (`!names types named t i j. ht_shape names types named t 0 i j ==>
    ?s ty. t = Var s ty /\ names i s /\ types j ty`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:term` (cases "term")) THEN
  REWRITE_TAC[ht_shape] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let HT_TM_NAME = prove
 (`!names types named x y u v.
    ht_codes names /\ ht_key names types named x u /\ ht_key names types named y v /\
    word_ushr x 62 = word 0 /\ word_ushr y 31 = word_ushr x 31
    ==> ?s m n. u = Var s m /\ v = Var s n /\
                types (val(ht_lo31 x)) m /\ types (val(ht_lo31 y)) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_ushr (y:int64) 62 = word 0 /\ ht_hi31 y = ht_hi31 x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `62 = 31 + 31`] THEN
      ONCE_REWRITE_TAC[GSYM WORD_USHR_COMPOSE] THEN
      ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[WORD_USHR_COMPOSE;ARITH_RULE `31 + 31 = 62`];
      ASM_REWRITE_TAC[ht_hi31]];ALL_TAC] THEN
  MAP_EVERY (fun q -> FIRST_ASSUM(fun h ->
     MP_TAC (MP (SPECL ([`names:num->string->bool`;`types:num->type->bool`;
      `named:num->term->bool`] @ q) HT_TM_NFIELDS) h)))
    [[`x:int64`;`u:term`];[`y:int64`;`v:term`]] THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_TM_VSHAPE)) THEN
  MAP_EVERY EXISTS_TAC [`s:string`;`ty':type`;`ty:type`] THEN
  ASM_REWRITE_TAC[term_INJ] THEN ASM_MESON_TAC[ht_codes]);;

let HT_TM_TYPE_CMP = REWRITE_RULE[ht_tm_contract] HT_TM_TYPES;;

let ht_tm_free_spec =
 `!pc base wire tb nodes named types names p il w d a b u v.
    named (val a) u /\ named (val b) v /\ d <= 393216 ==>
    ht_tm_cmp pc base wire tb nodes named types names p il w d
       (ht_tm_go pc 140 a b) (ht_vinst il u = v)`;;

let HT_TM_FREE = prove
 (ht_tm_free_spec,
  REPEAT GEN_TAC THEN ht_tm_start THEN
  let x = `read (memory :> bytes64 (ht_key_addr wire a)) s` in
  let y = `read (memory :> bytes64 (ht_key_addr wire b)) s` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`wire:int64`;`a:int64`;`b:int64`;x;y] HT_TM_VARIABLE) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_tm_go_tac THEN REWRITE_TAC[ht_tm_cont] THEN
  COND_CASES_TAC THENL [DISCH_TAC;SIMP_TAC[]] THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`named:num->term->bool`;
      x;y;`u:term`;`v:term`] HT_TM_NAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ht_tm_child `ht_tm_go pc 369 (ht_lo31 (read (memory :> bytes64 (ht_key_addr wire a)) s))
    (ht_lo31 (read (memory :> bytes64 (ht_key_addr wire b)) s))` `TYPE_SUBST il m = n` THENL
   [MATCH_MP_TAC HT_TM_TYPE_CMP THEN ASM_REWRITE_TAC[];ASM_REWRITE_TAC[ht_vinst;term_INJ]]);;
