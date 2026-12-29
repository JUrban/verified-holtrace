(* The type loop instantiates variable leaves simultaneously. A
   replacement is compared by ID, never instantiated a second time. *)
needs "../outer-proof/tleaf.ml";;

let HT_TM_TYFIELDS = prove
 (`!names types x t. ht_tykey names types x t ==>
    ht_tyshape names types t (val(word_ushr x 62)) (val(ht_hi31 x)) (val(ht_lo31 x))`,
  REWRITE_TAC[ht_tykey] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `tag:num` (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))))) THEN
  SUBGOAL_THEN `tag < 2 EXP 64 /\ a < 2 EXP 64 /\ b < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[HT_UNPACK;VAL_WORD;DIMINDEX_64;MOD_LT]]);;

let HT_TM_DOMAIN = prove
 (`!names types t k i j il. ht_tyshape names types t (val(k:int64)) i j ==>
    (k = word 0 ==> TYPE_SUBST il t = t) /\
    (k = word 1 ==> TYPE_SUBST il t = REV_ASSOCD t il t) /\
    (~(k = word 0) /\ ~(k = word 1) ==> ?m n. t = Fun m n /\ types i m /\ types j n)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:type` (cases "type")) THEN
  REWRITE_TAC[ht_tyshape;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;TYPE_SUBST;type_INJ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[]);;

let HT_TM_FUN = prove
 (`!names types t k i j. ht_tyshape names types t (val(k:int64)) i j /\ k = word 2
    ==> ?m n. t = Fun m n /\ types i m /\ types j n`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  STRUCT_CASES_TAC (ISPEC `t:type` (cases "type")) THEN
  REWRITE_TAC[ht_tyshape;VAL_WORD;DIMINDEX_64;type_INJ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let ht_tm_contract = new_definition
 `ht_tm_contract pc base wire tb nodes named types names p il w l <=>
    !a b r d. types (val a) l /\ types (val b) r /\ d <= 393216 ==>
    ht_tm_cmp pc base wire tb nodes named types names p il w d
       (ht_tm_go pc 369 a b) (TYPE_SUBST il l = r)`;;

let ht_tm_domain_spec =
 `!pc base wire tb nodes named types names p il w l.
    (!m n. l = Fun m n ==>
       ht_tm_contract pc base wire tb nodes named types names p il w m /\
       ht_tm_contract pc base wire tb nodes named types names p il w n)
    ==> ht_tm_contract pc base wire tb nodes named types names p il w l`;;

let HT_TM_DOMAIN_STEP = prove
 (ht_tm_domain_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (LABEL_TAC "fun") THEN
  GEN_REWRITE_TAC I [ht_tm_contract] THEN REPEAT GEN_TAC THEN ht_tm_start THEN
  let root i t = FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     MATCH_MP HT_TM_TYFIELDS (MP (SPECL [i;t] th) h) |> ASSUME_TAC)) in
  root `a:int64` `l:type` THEN root `b:int64` `r:type` THEN
  let x = `read (memory :> bytes64 (ht_key_addr tb a)) s` in
  let y = `read (memory :> bytes64 (ht_key_addr tb b)) s` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`tb:int64`;`a:int64`;`b:int64`;x;y;`word d:int64`;`read RBP s`]
    HT_TM_TYPE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_tm_go_tac THEN REWRITE_TAC[ht_tm_cont] THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(MP
   (SPECL [`names:num->string->bool`;`types:num->type->bool`;`l:type`;mk_comb(mk_comb(`word_ushr:int64->num->int64`,x),`62`);
           vsubst[x,`x:int64`] `val(ht_hi31 x)`;vsubst[x,`x:int64`] `val(ht_lo31 x)`;`il:(type#type)list`] HT_TM_DOMAIN) h)) THEN
  COND_CASES_TAC THENL [SIMP_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN ht_tm_child `ht_tm_go pc 551 a b` `l:type = r` THENL
     [MATCH_MP_TAC HT_TM_EQUAL THEN ASM_REWRITE_TAC[];ASM_SIMP_TAC[]];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN ht_tm_child `ht_tm_go pc 522 a b` `REV_ASSOCD (l:type) il l = r` THENL
     [MATCH_MP_TAC HT_TM_LEAF THEN ASM_REWRITE_TAC[];ASM_SIMP_TAC[]];ALL_TAC] THEN
  COND_CASES_TAC THENL [DISCH_TAC;SIMP_TAC[]] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     STRIP_ASSUME_TAC(MATCH_MP HT_TM_FUN (CONJ th (CONJUNCT1 h))))) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun g -> FIRST_ASSUM(fun h ->
     STRIP_ASSUME_TAC(MP th (CONJ g h))))) THEN
  REMOVE_THEN "fun" (fun ih -> FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ht_tm_contract] o MATCH_MP ih)) THEN
  SUBGOAL_THEN `d < 393216` ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];ALL_TAC] THEN
  ht_tm_child `ht_tm_push pc T T (read (memory :> bytes64 (ht_key_addr tb a)) s)
       (read (memory :> bytes64 (ht_key_addr tb b)) s)` `TYPE_SUBST il l = (r:type)` THENL
   [MATCH_MP_TAC HT_TM_PAIR THEN MAP_EVERY EXISTS_TAC
      [`TYPE_SUBST il m' = m`;`TYPE_SUBST il n' = n`] THEN
    ASM_REWRITE_TAC[TYPE_SUBST;type_INJ] THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[]]);;

let HT_TM_TYPES = prove
 (`!pc base wire tb nodes named types names p il w l.
     ht_tm_contract pc base wire tb nodes named types names p il w l`,
  MAP_EVERY X_GEN_TAC ht_tm_args THEN MATCH_MP_TAC type_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THEN
  MATCH_MP_TAC HT_TM_DOMAIN_STEP THEN REWRITE_TAC[type_INJ;type_DISTINCT] THEN
  ASM_MESON_TAC[]);;
