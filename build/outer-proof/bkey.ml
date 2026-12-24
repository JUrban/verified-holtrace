(* The fast path handles exactly the two primitive forms. The old
   decoder's Ind key is reserved as a private marker and must fall back. *)
needs "../outer-proof/tyextend.ml";;

let HT_BKEY_BOOL = prove
 (`!ds us. ht_full_type ds us (CONS 98 (ht_text "0bool")) = SOME Bool`,
  SUBGOAL_THEN `ht_read_mag (ht_text "0bool") = SOME(0,ht_text "bool")` ASSUME_TAC THENL
   [REWRITE_TAC[ht_read_mag;ht_scan;ht_text;ht_ascii;ht_digit;ht_value;NOT_CONS_NIL;
                 HD;TL;LENGTH;MAP;ht_skip] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[LET_DEF;LET_END_DEF;HD;TL;LENGTH;NOT_CONS_NIL;ht_skip] THEN
    CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  SUBGOAL_THEN `ht_symbol (ht_text "bool") = SOME "bool"` ASSUME_TAC THENL
   [REWRITE_TAC[HT_SYMBOL;NOT_CONS_NIL];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_full_type;HD;TL;NOT_CONS_NIL;ht_bind;FST;SND;ht_read_parameters;
                  ARITH_RULE `~(98 = 97)`;LE_0]);;

let HT_BKEY_PAIR = prove
 (`!us args i j rest.
    ht_read_pair (LENGTH us) args = SOME(i,j,rest) ==>
    i < LENGTH us /\ j < LENGTH us /\ 2 <= LENGTH args /\
    ht_read_parameters us 2 args = SOME([EL i us;EL j us],rest)`,
  REWRITE_TAC[HT_READ_PAIR] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL;LENGTH] o MATCH_MP HT_INDICES) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_indices]) THEN
  REWRITE_TAC[ht_indices;GSYM HT_READ_INDEX] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num list`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:num list`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  ASM_REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`;ht_read_parameters;ht_bind;FST;SND]);;

let HT_BKEY_FUN = prove
 (`!ds us payload args i j.
    ht_read_mag payload = SOME(2,args) /\
    ht_read_pair (LENGTH us) args = SOME(i,j,ht_text "fun")
    ==> ht_full_type ds us (CONS 98 payload) = SOME(Fun (EL i us) (EL j us))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BKEY_PAIR) THEN
  SUBGOAL_THEN `ht_symbol (ht_text "fun") = SOME "fun"` ASSUME_TAC THENL
   [REWRITE_TAC[HT_SYMBOL;NOT_CONS_NIL];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_full_type;HD;TL;NOT_CONS_NIL;ht_bind;FST;SND;LENGTH;
                  ARITH_RULE `~(98 = 97)`] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_BKEY_SLOT = prove
 (`!prior old layout us vs s i.
    ht_space layout /\ ht_known prior old layout us vs s ==> !ty. prior i ty ==> i < 2 EXP 31`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_known;ht_types_store] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(types:num->type->bool) i ty` ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  MP_TAC(MATCH_MP HT_GRAPH_BOUND
    (CONJ (ASSUME `ht_graph (ht_tykey names) types ks`)
          (ASSUME `(types:num->type->bool) i ty`))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_dictionary]) THEN ASM_ARITH_TAC);;

let HT_BKEY_EL = prove
 (`!prior us ws i.
    (!j ty. prior j ty ==> j < 2 EXP 31) /\
    ht_entries (ht_type_slot prior) us ws /\ i < LENGTH us
    ==> prior (val(EL i ws)) (EL i us) /\ val(EL i ws) < 2 EXP 31`,
  REWRITE_TAC[ht_entries;ht_type_slot] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `i:num` o check (is_imp o snd o dest_forall o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `j < 2 EXP 31` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `j < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]);;

let ht_bfast = new_definition
 `ht_bfast (k:int64) <=> ~(k = word 18446744073709551615) /\ ~(k = word 1)`;;

let HT_BKEY = prove
 (`!ds us prior ws payload k.
    (!j ty. prior j ty ==> j < 2 EXP 31) /\
    ht_entries (ht_type_slot prior) us ws /\
    ht_key_word(ht_tycon_key ws payload) = k /\ ht_bfast k
    ==> ?ty. ht_full_type ds us (CONS 98 payload) = SOME ty /\ ht_tykey (\i x. F) prior k ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_bfast] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ws:int64 list) = LENGTH(us:type list)` ASSUME_TAC THENL
   [FIRST_ASSUM (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ht_entries]);ALL_TAC] THEN
  UNDISCH_TAC `ht_key_word(ht_tycon_key ws payload) = k` THEN ASM_REWRITE_TAC[ht_tycon_key] THEN
  ASM_CASES_TAC `payload = ht_text "0bool"` THEN ASM_REWRITE_TAC[ht_key_word] THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `Bool` THEN REWRITE_TAC[HT_BKEY_BOOL;ht_tykey] THEN
    MAP_EVERY EXISTS_TAC [`0`;`0`;`0`] THEN REWRITE_TAC[ht_tyshape;ht_pack] THEN
    CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_CASES_TAC `payload = ht_text "0ind"` THEN ASM_REWRITE_TAC[ht_key_word] THEN
  MP_TAC(ISPEC `ht_read_mag payload` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `args:num list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[ht_bind;ht_key_word;FST;SND] THEN
  ASM_CASES_TAC `n = 2` THEN ASM_REWRITE_TAC[ht_key_word;ht_fun_key] THEN
  MP_TAC(ISPEC `ht_read_pair (LENGTH(us:type list)) args` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `zs:num list` ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[ht_bind;ht_key_word;FST;SND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_key_word] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `Fun (EL i us) (EL j us)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_BKEY_FUN THEN EXISTS_TAC `args:num list` THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BKEY_PAIR) THEN
  MAP_EVERY (fun q -> MP_TAC(SPECL [`prior:num->type->bool`;`us:type list`;`ws:int64 list`;q] HT_BKEY_EL))
    [`i:num`;`j:num`] THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ht_tykey] THEN
  MAP_EVERY EXISTS_TAC [`2`;`val(EL i (ws:int64 list))`;`val(EL j (ws:int64 list))`] THEN
  ASM_REWRITE_TAC[ht_tyshape] THEN CONV_TAC NUM_REDUCE_CONV);;
