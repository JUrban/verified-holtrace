(* The structural invariant of the term loop. It uses the type
   invariant for constants, free variables and abstraction domains. *)
needs "../outer-proof/tfields.ml";;

let ht_tm_local = new_definition
 `ht_tm_local pc base wire tb nodes named types names p il w l <=>
    !a b r d. nodes (val a) l /\ nodes (val b) r /\ d <= 393216 ==>
    ht_tm_cmp pc base wire tb nodes named types names p il w d
       (ht_tm_go pc 16 a b) (ht_linst il l = r)`;;

let ht_tm_induction_spec =
 `!pc base wire tb nodes named types names p il w l.
    (!m n. l = HApp m n ==>
       ht_tm_local pc base wire tb nodes named types names p il w m /\
       ht_tm_local pc base wire tb nodes named types names p il w n) /\
    (!ty n. l = HLam ty n ==> ht_tm_local pc base wire tb nodes named types names p il w n)
    ==> ht_tm_local pc base wire tb nodes named types names p il w l`;;

let HT_TM_INDUCTION = prove
 (ht_tm_induction_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "app") (LABEL_TAC "lam")) THEN
  GEN_REWRITE_TAC I [ht_tm_local] THEN REPEAT GEN_TAC THEN ht_tm_start THEN
  let root i t = FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     ASSUME_TAC(MP (SPECL [i;t] th) h))) in
  root `a:int64` `l:ht_local` THEN root `b:int64` `r:ht_local` THEN
  let x = `read (memory :> bytes64 (ht_key_addr base a)) s` in
  let y = `read (memory :> bytes64 (ht_key_addr base b)) s` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`base:int64`;`a:int64`;`b:int64`;x;y;`word d:int64`;`read RBP s`]
    HT_TM_TERM) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_tm_go_tac THEN REWRITE_TAC[ht_tm_cont] THEN
  ABBREV_TAC `x = read (memory :> bytes64 (ht_key_addr base a)) s` THEN
  ABBREV_TAC `y = read (memory :> bytes64 (ht_key_addr base b)) s` THEN
  SUBGOAL_THEN `val(word d:int64) = d` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  COND_CASES_TAC THENL [SIMP_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[DE_MORGAN_THM]) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h)) THEN
  let get x t lab = LABEL_TAC lab (MATCH_MP HT_SM_FIELDS
    (ASSUME (list_mk_comb(`ht_lkey`,[`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;x;t])))) in
  get `x:int64` `l:ht_local` "left" THEN get `y:int64` `r:ht_local` "right" THEN
  let shape k th =
    let inv h = STRIP_ASSUME_TAC(MATCH_MP th
      (REWRITE_RULE[ASSUME `word_ushr (y:int64) 62 = word_ushr x 62`;k;VAL_WORD;DIMINDEX_64] h
       |> CONV_RULE NUM_REDUCE_CONV)) in
    USE_THEN "left" inv THEN USE_THEN "right" inv in
  COND_CASES_TAC THENL
   [COND_CASES_TAC THENL [DISCH_TAC;SIMP_TAC[]] THEN
    shape (ASSUME `word_ushr (x:int64) 62 = word 2`) HT_SM_APP THEN
    REMOVE_THEN "app" (fun ih -> FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ht_tm_local] o MATCH_MP ih)) THEN
    ht_tm_child `ht_tm_push pc F F x y` `ht_linst il l = r` THENL
     [MATCH_MP_TAC HT_TM_PAIR THEN MAP_EVERY EXISTS_TAC
       [`ht_linst il l' = l''`;`ht_linst il r' = r''`] THEN
      ASM_REWRITE_TAC[ht_linst;ht_local_INJ] THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[]];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [COND_CASES_TAC THENL [DISCH_TAC;SIMP_TAC[]] THEN
    shape (ASSUME `word_ushr (x:int64) 62 = word 3`) HT_SM_LAM THEN
    REMOVE_THEN "lam" (fun ih -> FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ht_tm_local] o MATCH_MP ih)) THEN
    ht_tm_child `ht_tm_push pc T F x y` `ht_linst il l = r` THENL
     [MATCH_MP_TAC HT_TM_PAIR THEN MAP_EVERY EXISTS_TAC
       [`TYPE_SUBST il ty = ty'`;`ht_linst il r' = r''`] THEN
      ASM_REWRITE_TAC[ht_linst;ht_local_INJ] THEN
      CONJ_TAC THENL [MATCH_MP_TAC HT_TM_TYPE_CMP;FIRST_ASSUM MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[]];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [(let ref_shape x t eq =
      let h = ASSUME (list_mk_comb(`ht_lkey`,[`named:num->term->bool`;`types:num->type->bool`;
        `nodes:num->ht_local->bool`;x;t])) in
      STRIP_ASSUME_TAC(MATCH_MP HT_TM_REF (MATCH_MP HT_TM_ZERO (CONJ h eq))) in
    let left = ASSUME `word_ushr (x:int64) 62 = word 0` in
    ref_shape `x:int64` `l:ht_local` left THEN ref_shape `y:int64` `r:ht_local`
      (TRANS (ASSUME `word_ushr (y:int64) 62 = word_ushr x 62`) left) THEN
    COND_CASES_TAC THENL
     [COND_CASES_TAC THENL
       [DISCH_THEN ASSUME_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
        UNDISCH_THEN `y:int64 = x` SUBST_ALL_TAC THEN
        ASM_SIMP_TAC[ht_linst;ht_inst_ref];SIMP_TAC[]];ALL_TAC] THEN
    COND_CASES_TAC THENL [SIMP_TAC[];DISCH_TAC] THEN
    let free k = FIRST_ASSUM(fun h -> STRIP_ASSUME_TAC(MP h (ASSUME k))) in
    free `~(word_ushr (x:int64) 31 = word 0)` THEN free `~(word_ushr (y:int64) 31 = word 0)` THEN
    ht_tm_child `ht_tm_go pc 140 (word_ushr x 31) (word_ushr y 31)` `ht_vinst il v = v'` THENL
     [MATCH_MP_TAC HT_TM_FREE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ht_linst;ht_inst_ref;ht_local_INJ;ht_local_ref_INJ]]);
    ALL_TAC] THEN
  COND_CASES_TAC THENL [DISCH_TAC;SIMP_TAC[]] THEN
  let const h = STRIP_ASSUME_TAC(MATCH_MP HT_TM_CONST
    (CONJ (REWRITE_RULE[ASSUME `word_ushr (y:int64) 62 = word_ushr x 62`;
       REWRITE_RULE[GSYM ht_hi31] (AP_TERM `ht_lo31`
         (ASSUME `word_ushr (y:int64) 31 = word_ushr x 31`))] h)
     (end_itlist CONJ (map ASSUME [`~(word_ushr (x:int64) 62 = word 2)`;
       `~(word_ushr (x:int64) 62 = word 3)`;`~(word_ushr (x:int64) 62 = word 0)`])))) in
  USE_THEN "left" const THEN USE_THEN "right" const THEN
  ht_tm_child `ht_tm_go pc 369 (ht_lo31 x) (ht_lo31 y)` `TYPE_SUBST il ty = ty'` THENL
   [MATCH_MP_TAC HT_TM_TYPE_CMP THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[ht_linst;ht_local_INJ]]);;

let HT_TM_TREE = prove
 (`!pc base wire tb nodes named types names p il w l.
     ht_tm_local pc base wire tb nodes named types names p il w l`,
  MAP_EVERY X_GEN_TAC ht_tm_args THEN MATCH_MP_TAC ht_local_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THEN
  MATCH_MP_TAC HT_TM_INDUCTION THEN REWRITE_TAC[ht_local_INJ;ht_local_DISTINCT] THEN
  ASM_MESON_TAC[]);;
